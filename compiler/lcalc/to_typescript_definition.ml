(* This file is part of the Catala compiler, a specification language for tax
   and social benefits computation rules. Copyright (C) 2026 Inria

   Licensed under the Apache License, Version 2.0 (the "License"); you may not
   use this file except in compliance with the License. You may obtain a copy of
   the License at

   http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS, WITHOUT
   WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the
   License for the specific language governing permissions and limitations under
   the License. *)

open Catala_utils
open Shared_ast

let pp_sep sep fmt () = Format.fprintf fmt sep

let pp_list ~sep pp_elt fmt l =
  Format.pp_print_list ~pp_sep:(pp_sep sep) pp_elt fmt l

let format_var_name fmt v =
  Format.pp_print_string fmt
    (To_jsoo_interface.js_name_of_method
       (To_jsoo_interface.method_name
          (Format.asprintf "%a" To_ocaml.format_var v)))

let format_field_name ~input fmt f =
  Format.pp_print_string fmt (To_jsoo_interface.field_js_name ~input f)

let format_cons_name ~has_content fmt c =
  Format.pp_print_string fmt (To_jsoo_interface.cons_js_name ~has_content c)

let runtime_file = "./catala_runtime"

type used_names = {
  modules : String.Set.t ref;
  runtime : String.Set.t ref;
  local_types : String.Set.t;
}

let runtime_alias used name =
  if String.Set.mem name used.local_types then "Catala_runtime_" ^ name
  else name

let format_runtime_type used fmt name =
  used.runtime := String.Set.add name !(used.runtime);
  Format.pp_print_string fmt (runtime_alias used name)

let format_type_name used fmt (path, info) =
  match List.rev path with
  | [] -> Uid.MarkedString.format fmt info
  | m :: _ ->
    let m = Format.asprintf "%a" Uid.Module.format m in
    used.modules := String.Set.add m !(used.modules);
    Format.fprintf fmt "%s.%a" m Uid.MarkedString.format info

let is_unit_args = function [(TLit TUnit, _)] -> true | _ -> false

let rec format_typ used fmt (typ : typ) =
  match Mark.remove typ with
  | TLit TUnit | TTuple [] -> format_runtime_type used fmt "Unit"
  | TLit TBool -> Format.pp_print_string fmt "boolean"
  | TLit TInt -> format_runtime_type used fmt "Integer"
  | TLit TRat -> format_runtime_type used fmt "Decimal"
  | TLit TMoney -> format_runtime_type used fmt "Money"
  | TLit TDate -> format_runtime_type used fmt "Date"
  | TLit TDuration -> format_runtime_type used fmt "Duration"
  | TLit TPos -> format_runtime_type used fmt "CodeLocation"
  | TTuple ts ->
    Format.fprintf fmt "@[<hov 1>[%a]@]"
      (pp_list ~sep:",@ " (format_typ used))
      ts
  | TStruct s ->
    format_type_name used fmt (StructName.path s, StructName.get_info s)
  | TEnum e -> format_type_name used fmt (EnumName.path e, EnumName.get_info e)
  | TOption (TTuple [t; (TLit TPos, _)], _) ->
    (* Context variable: plain or optional value, without position *)
    Format.fprintf fmt "@[<hov 2>%a@ | %a<%a>@]" (format_typ used) t
      (format_runtime_type used) "Optional" (format_typ used) t
  | TArrow (args, (TOption (TTuple [t; (TLit TPos, _)], _), _)) ->
    (* Context function *)
    let args = if is_unit_args args then [] else args in
    Format.fprintf fmt "@[<hov 2>(%a) =>@ %a@ | %a<%a>@]"
      (pp_list ~sep:",@ " (fun fmt (i, t) ->
           Format.fprintf fmt "x%d: %a" i (format_typ used) t))
      (List.mapi (fun i t -> i, t) args)
      (format_typ used) t (format_runtime_type used) "Optional"
      (format_typ used) t
  | TOption t ->
    Format.fprintf fmt "@[<hov 2>%a<%a>@]" (format_runtime_type used) "Optional"
      (format_typ used) t
  | TArray t ->
    if needs_parens t then Format.fprintf fmt "(%a)[]" (format_typ used) t
    else Format.fprintf fmt "%a[]" (format_typ used) t
  | TArrow (args, ret) ->
    let args = if is_unit_args args then [] else args in
    Format.fprintf fmt "@[<hov 2>(%a) =>@ %a@]"
      (pp_list ~sep:",@ " (fun fmt (i, t) ->
           Format.fprintf fmt "x%d: %a" i (format_typ used) t))
      (List.mapi (fun i t -> i, t) args)
      (format_typ used) ret
  | TDefault t -> format_typ used fmt t
  | TForAll tb ->
    let _v, t = Bindlib.unmbind tb in
    format_typ used fmt t
  | TAbstract a when AbstractType.path a = [] ->
    Uid.MarkedString.format fmt (AbstractType.get_info a)
  | TAbstract _ | TVar _ | TClosureEnv -> Format.pp_print_string fmt "unknown"
  | TError -> assert false

and needs_parens t =
  match Mark.remove t with
  | TArrow _ -> true
  | TDefault t -> needs_parens t
  | _ -> false

let format_struct_decl used ~input fmt (name, fields) =
  let fields = StructField.Map.bindings fields in
  if fields = [] then
    Format.fprintf fmt "export type %a = %a;" Uid.MarkedString.format
      (StructName.get_info name) (format_runtime_type used) "Unit"
  else
    Format.fprintf fmt "@[<v>@[<v 2>export type %a = {@,%a@]@,};@]"
      Uid.MarkedString.format (StructName.get_info name)
      (pp_list ~sep:"@," (fun fmt (field, typ) ->
           let optional =
             input
             &&
             match Mark.remove typ with
             | TOption _
             (* Context function *)
             | TArrow (_, (TOption (TTuple [_; (TLit TPos, _)], _), _)) ->
               true
             | _ -> false
           in
           Format.fprintf fmt "@[<hov 2>%a%s:@ %a;@]" (format_field_name ~input)
             field
             (if optional then "?" else "")
             (format_typ used) typ))
      fields

let format_enum_decl used fmt (name, constrs) =
  let first = ref true in
  let pp_case fmt (cons, typ) =
    if !first then (
      first := false;
      Format.pp_print_custom_break fmt ~fits:("", 1, "") ~breaks:("", 0, "| "))
    else
      Format.pp_print_custom_break fmt ~fits:("", 1, "| ") ~breaks:("", 0, "| ");
    match Mark.remove typ with
    | TLit TUnit ->
      Format.fprintf fmt "\"%a\"" (format_cons_name ~has_content:false) cons
    | _ ->
      Format.fprintf fmt "@[<hov 2>{ %a:@ %a }@]"
        (format_cons_name ~has_content:true)
        cons (format_typ used) typ
  in
  Format.fprintf fmt "@[<hv 2>export type %a =%a;@]" Uid.MarkedString.format
    (EnumName.get_info name)
    (fun fmt -> List.iter (pp_case fmt))
    (EnumConstructor.Map.bindings constrs)

let format_ctx used fmt (ctx : decl_ctx) type_ordering =
  let is_public t = TypeIdent.Set.mem t ctx.ctx_public_types in
  let in_ordering s =
    List.exists
      (function TypeIdent.Struct s' -> StructName.equal s s' | _ -> false)
      type_ordering
  in
  let scope_structs =
    StructName.Map.fold
      (fun s _ acc -> if in_ordering s then acc else TypeIdent.Struct s :: acc)
      ctx.ctx_structs []
    |> List.rev
  in
  List.iter
    (function
      | TypeIdent.Struct s
        when StructName.path s = [] && is_public (TypeIdent.Struct s) ->
        Format.fprintf fmt "@,@,%a"
          (format_struct_decl used
             ~input:(To_jsoo_interface.is_scope_input_struct ctx s))
          (s, StructName.Map.find s ctx.ctx_structs)
      | TypeIdent.Enum e
        when EnumName.path e = []
             && (not (EnumName.equal e ConstantNames.option_enum))
             && is_public (TypeIdent.Enum e) ->
        Format.fprintf fmt "@,@,%a" (format_enum_decl used)
          (e, EnumName.Map.find e ctx.ctx_enums)
      | TypeIdent.Abstract t
        when AbstractType.path t = [] && is_public (TypeIdent.Abstract t) ->
        Format.fprintf fmt "@,@,export type %a = unknown;"
          Uid.MarkedString.format (AbstractType.get_info t)
      | _ -> ())
    (type_ordering @ scope_structs)

type 'v export =
  | Value of 'v * typ
  | Function of 'v * typ list * typ
  | Scope of 'v * StructName.t * StructName.t

let exports (code_items : 'm Ast.expr code_item_list) =
  let acc, _ =
    BoundList.fold_left code_items ~init:[] ~f:(fun acc item var ->
        match item with
        | Topdef (_, typ, Public, _) ->
          let rec aux typ =
            match Mark.remove typ with
            | TArrow (args, ret) | TDefault (TArrow (args, ret), _) ->
              Function (var, args, ret)
            | TForAll tb ->
              let _v, typ = Bindlib.unmbind tb in
              aux typ
            | _ -> Value (var, typ)
          in
          aux typ :: acc
        | ScopeDef (_, body) when body.scope_body_visibility = Public ->
          Scope
            (var, body.scope_body_input_struct, body.scope_body_output_struct)
          :: acc
        | _ -> acc)
  in
  List.rev acc

let format_params used fmt args =
  let args = if is_unit_args args then [] else args in
  pp_list ~sep:",@ "
    (fun fmt (i, t) -> Format.fprintf fmt "x%d: %a" i (format_typ used) t)
    fmt
    (List.mapi (fun i t -> i, t) args)

let format_scope_params ctx fmt input =
  if not (StructField.Map.is_empty (StructName.Map.find input ctx.ctx_structs))
  then
    Format.fprintf fmt "input: %a" Uid.MarkedString.format
      (StructName.get_info input)

let format_member used ctx fmt = function
  | Value (var, typ) ->
    Format.fprintf fmt "@[<hov 2>readonly %a:@ %a;@]" format_var_name var
      (format_typ used) typ
  | Function (var, args, ret) ->
    Format.fprintf fmt "@[<hov 2>%a(%a):@ %a;@]" format_var_name var
      (format_params used) args (format_typ used) ret
  | Scope (var, input, output) ->
    Format.fprintf fmt "@[<hov 2>%a(%a):@ %a;@]" format_var_name var
      (format_scope_params ctx) input Uid.MarkedString.format
      (StructName.get_info output)

let format_toplevel used ctx fmt = function
  | Value (var, typ) ->
    Format.fprintf fmt "@[<hov 2>export declare const %a:@ %a;@]"
      format_var_name var (format_typ used) typ
  | Function (var, args, ret) ->
    Format.fprintf fmt "@[<hov 2>export declare function %a(%a):@ %a;@]"
      format_var_name var (format_params used) args (format_typ used) ret
  | Scope (var, input, output) ->
    Format.fprintf fmt "@[<hov 2>export declare function %a(%a):@ %a;@]"
      format_var_name var (format_scope_params ctx) input
      Uid.MarkedString.format
      (StructName.get_info output)

let format_exports used ctx modname fmt exports =
  match modname with
  | Some m ->
    if exports = [] then
      Format.fprintf fmt "@,@,export declare const %s: %a;" m
        (format_runtime_type used) "Unit"
    else
      Format.fprintf fmt
        "@,@,@[<v>@[<v 2>export declare const %s: {@,%a@]@,};@]" m
        (pp_list ~sep:"@," (format_member used ctx))
        exports
  | None ->
    List.iter
      (fun e -> Format.fprintf fmt "@,@,%a" (format_toplevel used ctx) e)
      exports

let format_program
    output_file
    fmt
    (p : 'm Ast.program)
    (type_ordering : TypeIdent.t list) : unit =
  let modname =
    match p.module_name, output_file with
    | Some (n, _), _ -> Some (ModuleName.to_string n)
    | None, Some filename ->
      Some
        (String.capitalize_ascii
           (String.to_id
              File.(remove_extension (remove_extension (basename filename)))))
    | None, None -> None
  in
  let exports = exports p.code_items in
  let ctx = p.decl_ctx in
  let local_name get_info path x acc =
    if path x = [] then
      String.Set.add
        (Format.asprintf "%a" Uid.MarkedString.format (get_info x))
        acc
    else acc
  in
  let local_types =
    String.Set.empty
    |> StructName.Map.fold
         (fun s _ -> local_name StructName.get_info StructName.path s)
         ctx.ctx_structs
    |> EnumName.Map.fold
         (fun e _ -> local_name EnumName.get_info EnumName.path e)
         ctx.ctx_enums
    |> AbstractType.Set.fold
         (local_name AbstractType.get_info AbstractType.path)
         ctx.ctx_abstract_types
  in
  let used =
    {
      modules = ref String.Set.empty;
      runtime = ref String.Set.empty;
      local_types;
    }
  in
  let body = Buffer.create 4096 in
  let body_fmt = Format.formatter_of_buffer body in
  To_jsoo_interface.with_deferred_indent [body_fmt] (fun () ->
      Format.fprintf body_fmt "@[<v>%a%a@]@?"
        (fun fmt () -> format_ctx used fmt ctx type_ordering)
        ()
        (format_exports used ctx modname)
        exports);
  Format.fprintf fmt "@[<v>// Generated by the Catala compiler. Do not edit.";
  if not (String.Set.is_empty !(used.runtime)) then
    Format.fprintf fmt "@,@[<hv 2>import type {@ %a@;<1 -2>} from \"%s\";@]"
      (pp_list ~sep:",@ " (fun fmt name ->
           let alias = runtime_alias used name in
           if alias = name then Format.pp_print_string fmt name
           else Format.fprintf fmt "%s as %s" name alias))
      (String.Set.elements !(used.runtime))
      runtime_file;
  String.Set.iter
    (fun m -> Format.fprintf fmt "@,import type * as %s from \"./%s\";" m m)
    !(used.modules);
  Format.fprintf fmt "@]";
  Format.pp_print_string fmt (Buffer.contents body);
  Format.fprintf fmt "@."
