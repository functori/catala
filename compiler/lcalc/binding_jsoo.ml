(* This file is part of the Catala compiler, a specification language for tax
   and social benefits computation rules. Copyright (C) 2020 Inria, contributor:
   Denis Merigoux <denis.merigoux@inria.fr>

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

let pp dest fmt = Format.kdprintf (fun k -> List.iter k dest) fmt
let js_object_name = String.uncapitalize_ascii

let pp_let_head fmt (var, typ) =
  Format.fprintf fmt "@[<hov 2>let %a :@ %a =@]" To_ocaml.format_var var
    To_ocaml.format_typ typ

let format_code_items
    (js_object : string)
    (ppml : Format.formatter)
    (ppi : Format.formatter)
    (code_items : 'm Ast.expr code_item_list) =
  let first_val = ref true in
  let pp_val_sep fmt =
    if !first_val then Format.fprintf fmt "@,@," else Format.fprintf fmt "@,";
    first_val := false
  in
  let _exports =
    BoundList.iter code_items ~f:(fun var item ->
        match item with
        | Topdef (_name, typ, vis, _e) ->
          if vis = Public then (
            Format.fprintf ppi "%t@[<hov 2>val %a :@ %a@]" pp_val_sep
              To_ocaml.format_var var To_ocaml.format_typ typ;
            let rec aux bctx t =
              match Mark.remove t with
              | TArrow ([(TLit TUnit, _)], te) ->
                Format.fprintf ppml
                  "@,\
                   @,\
                   @[<hv 2>%a@ @[<hov 2>fun () ->@ @[<hov 2>%a@ (%s##%a_)@]@]@]"
                  pp_let_head (var, typ) To_jsoo_interface.format_typ_of te
                  js_object To_ocaml.format_var var
              | TArrow (lt, te) | TDefault (TArrow (lt, te), _) ->
                let args = List.mapi (fun i t -> i, t) lt in
                Format.fprintf ppml
                  "@,\
                   @,\
                   @[<hv 2>%a@ @[<hov 2>fun %a ->@ @[<hov 2>%a@ @[<hov \
                   1>(%s##%a_@ %a)@]@]@]@]"
                  pp_let_head (var, typ)
                  (Format.pp_print_list
                     ~pp_sep:(fun fmt () -> Format.pp_print_string fmt " ")
                     (fun fmt (i, _) -> Format.fprintf fmt "_x%d" i))
                  args To_jsoo_interface.format_typ_of te js_object
                  To_ocaml.format_var var
                  (Format.pp_print_list
                     ~pp_sep:(fun fmt () -> Format.fprintf fmt "@ ")
                     (fun fmt (i, t) ->
                       Format.fprintf fmt "@[<hov 1>(%a@ _x%d)@]"
                         To_jsoo_interface.format_typ_to t i))
                  args
              | TForAll tb ->
                let _v, t, bctx = Bindlib.unmbind_in bctx tb in
                aux bctx t
              | _ ->
                Format.fprintf ppml "@,@,@[<hv 2>%a@ @[<hov 2>%a@ %s##.%a_@]@]"
                  pp_let_head (var, typ) To_jsoo_interface.format_typ_of typ
                  js_object To_ocaml.format_var var
            in
            aux Bindlib.empty_ctxt typ)
        | ScopeDef (_name, body) ->
          if body.scope_body_visibility = Public then (
            let input = `Sname body.scope_body_input_struct in
            let output = `Sname body.scope_body_output_struct in
            Format.fprintf ppi "%t@[<hov 2>val %a_jsoo :@ %a.jsoo ->@ %a.jsoo@]"
              pp_val_sep To_ocaml.format_var var
              To_jsoo_interface.format_to_module_name input
              To_jsoo_interface.format_to_module_name output;
            Format.fprintf ppml
              "@,\
               @,\
               @[<hv 2>@[<hov 2>let %a_jsoo :@ %a.jsoo ->@ %a.jsoo =@]@ @[<hov \
               2>fun x ->@ @[<hov 2>%a.to_jsoo@ @[<hov 1>(%a@ @[<hov \
               1>(%a.of_jsoo x)@])@]@]@]@]"
              To_ocaml.format_var var To_jsoo_interface.format_to_module_name
              input To_jsoo_interface.format_to_module_name output
              To_jsoo_interface.format_to_module_name output To_ocaml.format_var
              var To_jsoo_interface.format_to_module_name input))
  in
  ()

let format_module_registration fmt modname =
  Format.fprintf fmt
    "@,\
     @,\
     @[<hv 2>let () =@ @[<hov 2>Catala_runtime.register_module@ \"%a\"@ []@ \
     \"%s\"@]@]"
    ModuleName.format_original modname Hash.external_placeholder

let format_program
    output_file
    ppml
    ~(hashf : Hash.t -> Hash.full)
    (p : 'm Ast.program)
    (type_ordering : TypeIdent.t list) : unit =
  ignore hashf;
  File.with_secondary_out_channel ~output_file ~ext:"mli"
  @@ fun _intf_file ppi ->
  let modname = Option.map fst p.module_name in
  let modname_str =
    match modname, output_file with
    | Some n, _ -> Some (ModuleName.to_string n)
    | None, Some filename ->
      Some
        (String.capitalize_ascii (String.to_id File.(basename filename -.- "")))
    | _ -> None
  in
  let js_object = js_object_name (Option.value modname_str ~default:"NoName") in
  To_jsoo_interface.with_deferred_indent [ppml; ppi]
  @@ fun () ->
  pp [ppml; ppi]
    "@[<v>[%@%@%@ocaml.warning \"-4-26-27-32-33-34-37-41-42-69\"]@,\
     @,\
     open Js_of_ocaml@,\
     open Catala_runtime@,\
     open Catala_runtime_jsoo";
  Option.iter
    (fun m ->
      Format.fprintf ppml "@,@,let %s = Js.Unsafe.js_expr \"%s\""
        (js_object_name m) m)
    modname_str;
  To_jsoo_interface.format_ctx ~include_:false ~js_object type_ordering ppml ppi
    p.decl_ctx modname;
  format_code_items js_object ppml ppi p.code_items;
  Option.iter (format_module_registration ppml) modname;
  pp [ppml; ppi] "@]@."
