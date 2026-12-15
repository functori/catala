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
let pp_sep sep fmt () = Format.fprintf fmt sep

let pp_list ~sep pp_elt fmt l =
  Format.pp_print_list ~pp_sep:(pp_sep sep) pp_elt fmt l

let pp_trailing_semi fmt () =
  Format.pp_print_custom_break fmt ~fits:("", 1, "") ~breaks:(";", -2, "")

let pp_record_fields pp_field fmt fields =
  Format.fprintf fmt "{@ %a%a}"
    (pp_list ~sep:";@ " pp_field)
    fields pp_trailing_semi ()

let pp_block
    ?(sep : (unit, Format.formatter, unit) format = "@,")
    ~opening
    ~closing
    pp_elt
    fmt
    l =
  match l with
  | [] -> Format.fprintf fmt "%t %s" opening closing
  | l ->
    Format.fprintf fmt "@[<v>@[<v 2>%t@,%a@]@,%s@]" opening
      (pp_list ~sep pp_elt) l closing

let pp_class_type name pp_method fmt methods =
  pp_block
    ~opening:(fun fmt -> Format.fprintf fmt "class type %s = object" name)
    ~closing:"end" pp_method fmt methods

let pp_object pp_field fmt fields =
  pp_block
    ~opening:(fun fmt -> Format.pp_print_string fmt "object%js")
    ~closing:"end" pp_field fmt fields

let pp_module ~name ~sig_ fmt items =
  pp_block ~sep:"@,@,"
    ~opening:(fun fmt ->
      Format.fprintf fmt "module %a %s" To_ocaml.format_to_module_name name
        (if sig_ then ": sig" else "= struct"))
    ~closing:"end"
    (fun fmt item -> item fmt)
    fmt items

let with_deferred_indent fmts f =
  let saved =
    List.map (fun fmt -> fmt, Format.pp_get_formatter_out_functions fmt ()) fmts
  in
  List.iter
    (fun (fmt, funs) ->
      let pending = ref 0 in
      let flush_indent () =
        let n = !pending in
        pending := 0;
        if n > 0 then funs.Format.out_indent n
      in
      Format.pp_set_formatter_out_functions fmt
        {
          funs with
          out_newline =
            (fun () ->
              pending := 0;
              funs.out_newline ());
          out_indent = (fun n -> pending := !pending + n);
          out_string =
            (fun s pos len ->
              if len > 0 then flush_indent ();
              funs.out_string s pos len);
          out_spaces =
            (fun n ->
              flush_indent ();
              funs.out_spaces n);
        })
    saved;
  Fun.protect f ~finally:(fun () ->
      List.iter
        (fun (fmt, funs) ->
          Format.pp_print_flush fmt ();
          Format.pp_set_formatter_out_functions fmt funs)
        saved)

let method_name = function
  | "" -> invalid_arg "empty method name"
  | s ->
    let s =
      if String.contains s '_' || List.mem s To_ocaml.ocaml_keywords then
        s ^ "_"
      else s
    in
    let code = Char.code (String.get s 0) in
    if code >= 65 && code <= 90 then "_" ^ s else s

let js_name_of_method m =
  let s =
    if String.length m > 1 && m.[0] = '_' then
      String.sub m 1 (String.length m - 1)
    else m
  in
  match String.rindex_opt s '_' with
  | Some i when i > 0 -> String.sub s 0 i
  | _ -> s

let is_method_compatible s =
  s <> ""
  && (match s.[0] with 'a' .. 'z' | 'A' .. 'Z' -> true | _ -> false)
  && String.for_all
       (function
         | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false)
       s

let method_name_of ~js ~ocaml =
  if is_method_compatible js then method_name js else method_name ocaml

let is_scope_input_struct ctx name =
  ScopeName.Map.exists
    (fun _ scope -> StructName.equal name scope.in_struct_name)
    ctx.ctx_scopes

let remove_in_suffix s =
  if String.length s > 3 && String.ends_with ~suffix:"_in" s then
    String.sub s 0 (String.length s - 3)
  else s

let field_method_name ~input field =
  let adjust = if input then remove_in_suffix else Fun.id in
  method_name_of
    ~js:(adjust (StructField.original_string field))
    ~ocaml:
      (adjust
         (Format.asprintf "%a" To_ocaml.format_struct_field_name (None, field)))

let cons_method_name cons =
  method_name_of
    ~js:(EnumConstructor.original_string cons)
    ~ocaml:(Format.asprintf "%a" To_ocaml.format_enum_cons_name cons)

let field_js_name ~input field =
  js_name_of_method (field_method_name ~input field)

let cons_js_name ~has_content cons =
  if has_content then js_name_of_method (cons_method_name cons)
  else EnumConstructor.original_string cons

let format_method_var fmt v =
  let s = Format.asprintf "%a" To_ocaml.format_var v in
  Format.fprintf fmt "%s" (method_name s)

let format_struct_field_name ~input fmt field =
  Format.pp_print_string fmt (field_method_name ~input field)

let format_enum_cons_name fmt cons =
  Format.pp_print_string fmt (cons_method_name cons)

let typ_needs_parens (e : typ) : bool =
  match Mark.remove e with TArrow _ -> true | _ -> false

let format_to_module_name fmt s =
  let p, i =
    match s with
    | `Sname s -> StructName.path s, StructName.get_info s
    | `Ename s -> EnumName.path s, EnumName.get_info s
    | `Aname s -> AbstractType.path s, AbstractType.get_info s
  in
  Format.fprintf fmt "%a%a"
    (pp_list ~sep:"" (fun ppf m ->
         Format.fprintf ppf "%a_jsoo." Uid.Module.format m))
    p Uid.MarkedString.format i

let numbered l = List.mapi (fun i t -> i, t) l

let pp_numbered_vars prefix fmt l =
  pp_list ~sep:" " (fun fmt (i, _) -> Format.fprintf fmt "%s%d" prefix i) fmt l

let format_typ ~code_item (fmt : Format.formatter) (typ : typ) : unit =
  let rec aux bctx fmt typ =
    let with_parens (fmt : Format.formatter) (t : typ) =
      if typ_needs_parens t then Format.fprintf fmt "(%a)" (aux bctx) t
      else aux bctx fmt t
    in
    match Mark.remove typ with
    | TOption (TTuple [t; (TLit TPos, _)], _) ->
      (* Context variable: the position is hidden from JS *)
      Format.fprintf fmt "%a@ Optional.jsoo" with_parens t
    | TArrow (t1, ((TOption (TTuple [_; (TLit TPos, _)], _), _) as t2)) ->
      (* Context function: can be omitted *)
      Format.fprintf fmt "@[<hov 1>(%a)@]@ Js.Optdef.t"
        (pp_list ~sep:" ->@ " with_parens)
        (t1 @ [t2])
    | TLit l -> Format.fprintf fmt "%a_jsoo" Print.tlit l
    | TTuple [] -> Format.fprintf fmt "unit_jsoo"
    | TTuple _ -> Format.fprintf fmt "Js.Unsafe.any@ Js.js_array@ Js.t"
    | TStruct s -> Format.fprintf fmt "%a.jsoo" format_to_module_name (`Sname s)
    | TOption t -> Format.fprintf fmt "%a@ Optional.jsoo" with_parens t
    | TDefault t -> aux bctx fmt t
    | TEnum e -> Format.fprintf fmt "%a.jsoo" format_to_module_name (`Ename e)
    | TAbstract _ -> Format.fprintf fmt "Js.Unsafe.any"
    | TArrow (t1, t2) ->
      Format.fprintf fmt "@[<hov>%a@]"
        (pp_list ~sep:" ->@ " with_parens)
        (t1 @ [t2])
    | TArray t1 -> Format.fprintf fmt "%a@ Js.js_array@ Js.t" with_parens t1
    | TVar _ -> Format.fprintf fmt "Js.Unsafe.any"
    | TForAll tb ->
      let _v, typ, bctx = Bindlib.unmbind_in bctx tb in
      aux bctx fmt typ
    | TClosureEnv -> Format.fprintf fmt "Js.Unsafe.any"
    | TError -> assert false
  in
  let rec is_arrow bctx typ =
    match Mark.remove typ with
    | TArrow (_, (TOption (TTuple [_; (TLit TPos, _)], _), _)) ->
      (* Context function: wrapped in [Js.Optdef.t] *)
      false
    | TArrow _ -> true
    | TDefault t -> is_arrow bctx t
    | TForAll tb ->
      let _v, typ, bctx = Bindlib.unmbind_in bctx tb in
      is_arrow bctx typ
    | _ -> false
  in
  if (not code_item) && is_arrow Bindlib.empty_ctxt typ then
    Format.fprintf fmt "@[<hov 1>(%a)@]" (aux Bindlib.empty_ctxt) typ
  else Format.fprintf fmt "@[<hov 2>%a@]" (aux Bindlib.empty_ctxt) typ

let format_fun_conversion ~conv_args ~conv_res fmt (t1, t2) =
  let args = numbered t1 in
  Format.fprintf fmt
    "@[<hov 2>(fun f ->@ @[<hov 2>(fun %a ->@ %a@ @[<hov 1>(f@ %a)@])@])@]"
    (pp_numbered_vars "_x") args conv_res t2
    (pp_list ~sep:"@ " (fun fmt (i, t) ->
         Format.fprintf fmt "@[<hov 1>(%a@ _x%d)@]" conv_args t i))
    args

let rec format_typ_to (fmt : Format.formatter) (typ : typ) : unit =
  let rec aux bctx fmt typ =
    match Mark.remove typ with
    | TLit l -> Format.fprintf fmt "%a_to_jsoo" Print.tlit l
    | TTuple [] -> Format.fprintf fmt "unit_to_jsoo"
    | TTuple l ->
      let l = numbered l in
      Format.fprintf fmt
        "@[<hv 2>(fun (%a) ->@ @[<hov 2>Js.array@ @[<hv 3>[| %a |]@]@])@]"
        (pp_list ~sep:", " (fun fmt (i, _) -> Format.fprintf fmt "_t%d" i))
        l
        (pp_list ~sep:";@ " (fun fmt (i, t) ->
             Format.fprintf fmt "@[<hov 2>Js.Unsafe.inject@ (%a _t%d)@]"
               (aux bctx) t i))
        l
    | TStruct s ->
      Format.fprintf fmt "%a.to_jsoo" format_to_module_name (`Sname s)
    | TOption (TTuple [t; (TLit TPos, _)], _) ->
      (* Context variable: drops the position *)
      Format.fprintf fmt
        "@[<hov 2>(fun x ->@ Optional.to_jsoo@ @[<hov 2>(fun (v, _) ->@ %a@ \
         v)@]@ x)@]"
        (aux bctx) t
    | TArrow (t1, ((TOption (TTuple [_; (TLit TPos, _)], _), _) as t2)) ->
      (* Context function *)
      Format.fprintf fmt
        "@[<hov 2>(fun f ->@ Js.Optdef.return@ @[<hov 1>(%a@ f)@])@]"
        (format_fun_conversion ~conv_args:format_typ_of ~conv_res:(aux bctx))
        (t1, t2)
    | TOption t ->
      Format.fprintf fmt "@[<hov 2>(fun x ->@ Optional.to_jsoo@ %a@ x)@]"
        (aux bctx) t
    | TDefault t -> aux bctx fmt t
    | TEnum e ->
      Format.fprintf fmt "%a.to_jsoo" format_to_module_name (`Ename e)
    | TAbstract e ->
      Format.fprintf fmt "@[<hov 1>(external_to_jsoo@ %a.rtype)@]"
        To_ocaml.format_to_module_name (`Aname e)
    | TArrow (t1, t2) ->
      format_fun_conversion ~conv_args:format_typ_of ~conv_res:(aux bctx) fmt
        (t1, t2)
    | TArray t1 -> (
      match Mark.remove t1 with
      | TVar _ | TClosureEnv -> Format.fprintf fmt "Js.array"
      | _ ->
        Format.fprintf fmt
          "@[<hov 2>(fun a ->@ @[<hov 2>Js.array@ @[<hov 1>(Array.map@ %a@ \
           a)@]@])@]"
          (aux bctx) t1)
    | TVar _ -> Format.fprintf fmt "Js.Unsafe.inject"
    | TForAll tb ->
      let _v, typ, bctx = Bindlib.unmbind_in bctx tb in
      aux bctx fmt typ
    | TClosureEnv -> Format.fprintf fmt "Js.Unsafe.inject"
    | TError -> assert false
  in
  aux Bindlib.empty_ctxt fmt typ

and format_typ_of (fmt : Format.formatter) (typ : typ) : unit =
  let rec aux bctx fmt typ =
    match Mark.remove typ with
    | TLit l -> Format.fprintf fmt "%a_of_jsoo" Print.tlit l
    | TTuple [] -> Format.fprintf fmt "unit_of_jsoo"
    | TTuple l ->
      Format.fprintf fmt "@[<hv 2>(fun js ->@ @[<hv 1>(%a)@])@]"
        (pp_list ~sep:",@ " (fun fmt (i, t) ->
             Format.fprintf fmt
               "(@[<hv>let v = Js.Optdef.to_option (Js.array_get js %d) in@ \
                match v with@ | None -> invalid_arg \"no value in tuple \
                position %d\"@ @[<hov 2>| Some v ->@ %a@ (Js.Unsafe.coerce \
                v)@]@])"
               i i (aux bctx) t))
        (numbered l)
    | TStruct s ->
      Format.fprintf fmt "%a.of_jsoo" format_to_module_name (`Sname s)
    | TOption (TTuple [t; (TLit TPos, _)], _) ->
      (* Context variable: adds the position of its declared type *)
      Format.fprintf fmt
        "@[<hov 2>(fun x ->@ Optional.of_jsoo@ @[<hov 2>(fun v ->@ @[<hov \
         1>(%a@ v,@ %a)@])@]@ x)@]"
        (aux bctx) t To_ocaml.format_pos (Mark.get t)
    | TArrow (t1, ((TOption (TTuple [_; (TLit TPos, _)], _), _) as t2)) ->
      (* Context function: when omitted, always [Absent] *)
      Format.fprintf fmt
        "@[<hv 2>(fun f ->@ @[<v>match Js.Optdef.to_option f with@,\
         @[<hov 2>| None ->@ (fun %a -> Optional.Absent)@]@,\
         @[<hov 2>| Some f ->@ %a@ f@]@])@]"
        (pp_list ~sep:" " (fun fmt _ -> Format.pp_print_string fmt "_"))
        t1
        (format_fun_conversion ~conv_args:format_typ_to ~conv_res:(aux bctx))
        (t1, t2)
    | TOption t ->
      Format.fprintf fmt "@[<hov 2>(fun x ->@ Optional.of_jsoo@ %a@ x)@]"
        (aux bctx) t
    | TDefault t -> aux bctx fmt t
    | TEnum e ->
      Format.fprintf fmt "%a.of_jsoo" format_to_module_name (`Ename e)
    | TAbstract e ->
      Format.fprintf fmt "@[<hov 1>(external_of_jsoo@ ~pos:%a@ %a.rtype)@]"
        To_ocaml.format_pos
        (Mark.get (AbstractType.get_info e))
        To_ocaml.format_to_module_name (`Aname e)
    | TArrow (t1, t2) ->
      format_fun_conversion ~conv_args:format_typ_to ~conv_res:(aux bctx) fmt
        (t1, t2)
    | TArray t1 -> (
      match Mark.remove t1 with
      | TVar _ | TClosureEnv -> Format.fprintf fmt "Js.to_array"
      | _ ->
        Format.fprintf fmt
          "@[<hov 2>(fun js ->@ @[<hov 2>Array.map@ %a@ (Js.to_array js)@])@]"
          (aux bctx) t1)
    | TVar _ -> Format.fprintf fmt "Js.Unsafe.coerce"
    | TForAll tb ->
      let _v, typ, bctx = Bindlib.unmbind_in bctx tb in
      aux bctx fmt typ
    | TClosureEnv -> Format.fprintf fmt "Js.Unsafe.coerce"
    | TError -> assert false
  in
  aux Bindlib.empty_ctxt fmt typ

let format_jsoo_type_decls fmt =
  Format.fprintf fmt
    "type jsoo = jsoo_ct Js.t@,\
     @,\
     val to_jsoo : t -> jsoo@,\
     val of_jsoo : jsoo -> t"

let pp_val_rtype fmt = Format.pp_print_string fmt "val rtype : t Value.ty"

let format_ctx
    ~(include_ : bool)
    ?(js_object : string option)
    (type_ordering : TypeIdent.t list)
    (ppml : Format.formatter)
    (ppi : Format.formatter)
    (ctx : decl_ctx)
    (_modname : ModuleName.t option) : unit =
  let format_abstract_decl name =
    Option.iter
      (fun js_object ->
        Format.fprintf ppi "@,@,@[<hv 2>module %a :@ CatalaType@]"
          To_ocaml.format_to_module_name (`Aname name);
        Format.fprintf ppml
          "@,\
           @,\
           @[<v 2>module %a = JsExternalType (struct@,\
           let name = \"%a\"@,\
           @[<hov 2>let implementation =@ Js.Unsafe.get %s \"%a\"@]@;\
           <1 -2>end)@]"
          To_ocaml.format_to_module_name (`Aname name)
          AbstractType.format_original name js_object
          AbstractType.format_original name)
      js_object
  in
  let format_struct_decl (struct_name, struct_fields) =
    if TypeIdent.(Set.mem (Struct struct_name) ctx.ctx_public_types) then (
      let name = `Sname struct_name in
      let fields = StructField.Map.bindings struct_fields in
      let input = is_scope_input_struct ctx struct_name in
      let pp_include fmt =
        Format.fprintf fmt "include %a" To_ocaml.format_to_module_name name
      in
      let pp_type_t ~alias fmt =
        if fields = [] then Format.fprintf fmt "type t = unit"
        else
          Format.fprintf fmt "@[<hv 2>type t = %t%a@]"
            (fun fmt ->
              if alias then
                Format.fprintf fmt "%a.t = " To_ocaml.format_to_module_name name)
            (pp_record_fields (fun fmt (field, typ) ->
                 Format.fprintf fmt "@[<hov 2>%a :@ %a@]"
                   To_ocaml.format_struct_field_name (None, field)
                   To_ocaml.format_typ typ))
            fields
      in
      let pp_rtype fmt =
        Format.fprintf fmt
          "%t@,@,@[<hv 2>let rtype =@ @[<hv 2>Value.Struct %a@]@]"
          (pp_type_t ~alias:false)
          (pp_record_fields (fun fmt pp_field -> pp_field fmt))
          [
            (fun fmt ->
              Format.fprintf fmt "name = %S"
                (StructName.original_base struct_name));
            (fun fmt ->
              Format.fprintf fmt
                "@[<hv 2>fields =@ @[<hov 2>(fun t ->@ @[<hv 1>[%a]@])@]@]"
                (pp_list ~sep:";@ " (fun fmt (field, typ) ->
                     Format.fprintf fmt "@[<hov 1>(%S,@ %a@ t.%a)@]"
                       (StructField.original_string field)
                       To_ocaml.format_embedding typ
                       To_ocaml.format_struct_field_name (None, field)))
                fields);
          ]
      in
      let pp_impl_type = if include_ then pp_include else pp_rtype in
      if fields = [] then (
        Format.fprintf ppi "@,@,%a"
          (pp_module ~name ~sig_:true)
          [
            (fun fmt ->
              Format.fprintf fmt
                "type t = unit@,\
                 %t@,\
                 type jsoo = unit_jsoo@,\
                 @,\
                 val to_jsoo : t -> jsoo@,\
                 val of_jsoo : jsoo -> t"
                pp_val_rtype);
          ];
        Format.fprintf ppml "@,@,%a"
          (pp_module ~name ~sig_:false)
          [
            pp_impl_type;
            (fun fmt -> Format.fprintf fmt "type jsoo = unit_jsoo");
            (fun fmt ->
              Format.fprintf fmt
                "let to_jsoo = unit_to_jsoo@,let of_jsoo = unit_of_jsoo");
          ])
      else
        let pp_class_type_jsoo_ct fmt =
          pp_class_type "jsoo_ct"
            (fun fmt (field, typ) ->
              Format.fprintf fmt "@[<hov 2>method %a :@ %a@ Js.prop@]"
                (format_struct_field_name ~input)
                field
                (format_typ ~code_item:false)
                typ)
            fmt fields
        in
        Format.fprintf ppi "@,@,%a"
          (pp_module ~name ~sig_:true)
          [
            (fun fmt ->
              Format.fprintf fmt "%t@,%t"
                (pp_type_t ~alias:include_)
                pp_val_rtype);
            pp_class_type_jsoo_ct;
            format_jsoo_type_decls;
          ];
        Format.fprintf ppml "@,@,%a"
          (pp_module ~name ~sig_:false)
          [
            pp_impl_type;
            pp_class_type_jsoo_ct;
            (fun fmt -> Format.fprintf fmt "type jsoo = jsoo_ct Js.t");
            (fun fmt ->
              Format.fprintf fmt "@[<v 2>let to_jsoo x =@,%a@]"
                (pp_object (fun fmt (field, typ) ->
                     Format.fprintf fmt
                       "@[<hv 2>val mutable %a =@ @[<hov 2>%a@ x.%a@]@]"
                       (format_struct_field_name ~input)
                       field format_typ_to typ To_ocaml.format_struct_field_name
                       (None, field)))
                fields);
            (fun fmt ->
              Format.fprintf fmt "@[<hv 2>let of_jsoo js =@ @[<hv 2>%a@]@]"
                (pp_record_fields (fun fmt (field, typ) ->
                     Format.fprintf fmt "@[<hv 2>%a =@ @[<hov 2>%a@ js##.%a@]@]"
                       To_ocaml.format_struct_field_name (None, field)
                       format_typ_of typ
                       (format_struct_field_name ~input)
                       field))
                fields);
          ])
  in
  let format_enum_decl (enum_name, enum_cons) =
    if TypeIdent.(Set.mem (Enum enum_name) ctx.ctx_public_types) then (
      let name = `Ename enum_name in
      let variants = EnumConstructor.Map.bindings enum_cons in
      let has_content = function TLit TUnit, _ -> false | _ -> true in
      let empty_variants, content_variants =
        List.partition (fun (_, typ) -> not (has_content typ)) variants
      in
      let pp_type_t ~alias fmt =
        Format.fprintf fmt "@[<hv 2>type t =%t@ %a@]"
          (fun fmt ->
            if alias then
              Format.fprintf fmt " %a.t =" To_ocaml.format_to_module_name name)
          (pp_list ~sep:"@ " (fun fmt (cons, typ) ->
               if has_content typ then
                 Format.fprintf fmt "@[<hov 2>| %a of@ %a@]"
                   To_ocaml.format_enum_cons_name cons To_ocaml.format_typ typ
               else
                 Format.fprintf fmt "| %a" To_ocaml.format_enum_cons_name cons))
          variants
      in
      let pp_rtype fmt =
        Format.fprintf fmt
          "%t@,@,@[<hv 2>let rtype =@ @[<hv 2>Value.Enum %a@]@]"
          (pp_type_t ~alias:false)
          (pp_record_fields (fun fmt pp_field -> pp_field fmt))
          [
            (fun fmt ->
              Format.fprintf fmt "name = %S" (EnumName.original_base enum_name));
            (fun fmt ->
              Format.fprintf fmt "@[<v 2>constr =@,(@[<v>function@,%a)@]@]"
                (pp_list ~sep:"@," (fun fmt (i, (cons, typ)) ->
                     if has_content typ then
                       Format.fprintf fmt
                         "@[<hov 2>| %a x ->@ @[<hov 2>(%d,@ %S,@ Some (%a@ \
                          x))@]@]"
                         To_ocaml.format_enum_cons_name cons i
                         (EnumConstructor.original_string cons)
                         To_ocaml.format_embedding typ
                     else
                       Format.fprintf fmt "@[<hov 2>| %a ->@ (%d, %S, None)@]"
                         To_ocaml.format_enum_cons_name cons i
                         (EnumConstructor.original_string cons)))
                (numbered variants));
          ]
      in
      let pp_impl_type fmt =
        if include_ then
          Format.fprintf fmt "include %a" To_ocaml.format_to_module_name name
        else pp_rtype fmt
      in
      let pp_jsoo_ct fmt =
        if content_variants = [] then
          Format.pp_print_string fmt "type jsoo_ct = Js.js_string"
        else
          pp_class_type "jsoo_ct"
            (fun fmt (cons, typ) ->
              Format.fprintf fmt
                "@[<hov 2>method %a :@ %a@ Js.optdef@ Js.prop@]"
                format_enum_cons_name cons
                (format_typ ~code_item:false)
                typ)
            fmt variants
      in
      let pp_to_jsoo fmt =
        Format.fprintf fmt
          "@[<v 2>let to_jsoo x : jsoo =@,@[<v>match x with@,%a@]@]"
          (pp_list ~sep:"@," (fun fmt (cons, typ) ->
               if has_content typ then
                 Format.fprintf fmt
                   "@[<v 2>| %a x ->@,@[<v 2>Js.Unsafe.coerce@,(%a)@]@]"
                   To_ocaml.format_enum_cons_name cons
                   (pp_object (fun fmt () ->
                        Format.fprintf fmt
                          "@[<hov 2>val mutable %a =@ @[<hov 2>Js.def@ @[<hov \
                           1>(%a@ x)@]@]@]"
                          format_enum_cons_name cons format_typ_to typ))
                   [()]
               else
                 Format.fprintf fmt
                   "@[<hov 2>| %a ->@ @[<hov 2>Js.Unsafe.coerce@ @[<hov \
                    1>(Js.string@ %S)@]@]@]"
                   To_ocaml.format_enum_cons_name cons
                   (cons_js_name ~has_content:false cons)))
          variants
      in
      let pp_string_match fmt js =
        Format.fprintf fmt
          "@[<v>match Js.to_string %s with@,\
           %a%t@[<hov 2>| s ->@ invalid_arg@ (\"unknown case: \" ^ s)@]@]"
          js
          (pp_list ~sep:"@," (fun fmt (cons, _) ->
               Format.fprintf fmt "@[<hov 2>| %S ->@ %a@]"
                 (cons_js_name ~has_content:false cons)
                 To_ocaml.format_enum_cons_name cons))
          empty_variants
          (fun fmt -> if empty_variants <> [] then Format.pp_print_cut fmt ())
      in
      let pp_object_match fmt =
        Format.fprintf fmt
          "@[<v>@[<hv 2>match@ @[<hv 1>(%a)@]@;\
           <1 -2>with@]@,\
           %a@,\
           | _ -> invalid_arg \"unknown case %a\"@]"
          (pp_list ~sep:",@ " (fun fmt (cons, _) ->
               Format.fprintf fmt "@[<hov 2>Js.Optdef.to_option@ js##.%a@]"
                 format_enum_cons_name cons))
          content_variants
          (pp_list ~sep:"@," (fun fmt (cons, typ) ->
               Format.fprintf fmt
                 "@[<hov 2>| %a ->@ @[<hov 2>%a@ @[<hov 1>(%a@ _c)@]@]@]"
                 (pp_list ~sep:", " (fun fmt (cons2, _) ->
                      Format.pp_print_string fmt
                        (if EnumConstructor.equal cons cons2 then "Some _c"
                         else "_")))
                 content_variants To_ocaml.format_enum_cons_name cons
                 format_typ_of typ))
          content_variants EnumName.format enum_name
      in
      let pp_of_jsoo fmt =
        if content_variants = [] then
          Format.fprintf fmt "@[<v 2>let of_jsoo (js : jsoo) =@,%a@]"
            pp_string_match "js"
        else if empty_variants = [] then
          Format.fprintf fmt "@[<v 2>let of_jsoo (js : jsoo) =@,%t@]"
            pp_object_match
        else
          Format.fprintf fmt
            "@[<v 2>let of_jsoo (js : jsoo) =@,\
             @[<v>@[<v 2>if Js.to_string (Js.typeof js) = \"string\" then@,\
             %a@]@,\
             @[<v 2>else@,\
             %t@]@]@]"
            pp_string_match "(Js.Unsafe.coerce js)" pp_object_match
      in
      Format.fprintf ppi "@,@,%a"
        (pp_module ~name ~sig_:true)
        [
          (fun fmt ->
            Format.fprintf fmt "%t@,%t" (pp_type_t ~alias:include_) pp_val_rtype);
          pp_jsoo_ct;
          format_jsoo_type_decls;
        ];
      Format.fprintf ppml "@,@,%a"
        (pp_module ~name ~sig_:false)
        [
          pp_impl_type;
          pp_jsoo_ct;
          (fun fmt -> Format.fprintf fmt "type jsoo = jsoo_ct Js.t");
          pp_to_jsoo;
          pp_of_jsoo;
        ])
  in
  let is_in_type_ordering s =
    List.exists
      (fun struct_or_enum ->
        match struct_or_enum with
        | TypeIdent.Enum _ | TypeIdent.Abstract _ -> false
        | TypeIdent.Struct s' -> s = s')
      type_ordering
  in
  let scope_structs =
    List.map
      (fun (s, _) -> TypeIdent.Struct s)
      (StructName.Map.bindings
         (StructName.Map.filter
            (fun s _ -> not (is_in_type_ordering s))
            ctx.ctx_structs))
  in
  List.iter
    (function
      | TypeIdent.Struct s ->
        let def = StructName.Map.find s ctx.ctx_structs in
        if StructName.path s = [] then format_struct_decl (s, def)
      | TypeIdent.Enum e ->
        if EnumName.equal e ConstantNames.option_enum then ()
        else
          let def = EnumName.Map.find e ctx.ctx_enums in
          if EnumName.path e = [] then format_enum_decl (e, def)
      | TypeIdent.Abstract t ->
        if AbstractType.path t = [] then format_abstract_decl t)
    (type_ordering @ scope_structs)

let format_code_items
    (ppml : Format.formatter)
    (code_items : 'm Ast.expr code_item_list) =
  let pp_let_head fmt (var, pp_typ) =
    Format.fprintf fmt "@[<hov 2>let %a_jsoo :@ %t =@]" To_ocaml.format_var var
      pp_typ
  in
  let acc, _exports =
    BoundList.fold_left code_items ~init:[] ~f:(fun acc item var ->
        match item with
        | Topdef (_name, typ, vis, _e) ->
          if vis = Public then
            let rec aux bctx typ =
              match Mark.remove typ with
              | TArrow (lt, te) | TDefault (TArrow (lt, te), _) ->
                let args = numbered lt in
                Format.fprintf ppml
                  "@,\
                   @,\
                   @[<hv 2>%a@ @[<hov 2>fun %a ->@ @[<hov 2>%a@ @[<hov 1>(%a@ \
                   %a)@]@]@]@]"
                  pp_let_head
                  (var, fun fmt -> format_typ ~code_item:true fmt typ)
                  (pp_numbered_vars "_x") args format_typ_to te
                  To_ocaml.format_var var
                  (pp_list ~sep:"@ " (fun fmt (i, t) ->
                       Format.fprintf fmt "@[<hov 1>(%a@ _x%d)@]" format_typ_of
                         t i))
                  args;
                `meth (var, lt, te)
              | TForAll tb ->
                let _v, typ, bctx = Bindlib.unmbind_in bctx tb in
                aux bctx typ
              | _ ->
                Format.fprintf ppml "@,@,@[<hv 2>%a@ @[<hov 2>%a@ %a@]@]"
                  pp_let_head
                  (var, fun fmt -> format_typ ~code_item:true fmt typ)
                  format_typ_to typ To_ocaml.format_var var;
                `value (var, typ)
            in
            aux Bindlib.empty_ctxt typ :: acc
          else acc
        | ScopeDef (_name, body) ->
          if body.scope_body_visibility = Public then (
            let input = `Sname body.scope_body_input_struct in
            let output = `Sname body.scope_body_output_struct in
            Format.fprintf ppml
              "@,\
               @,\
               @[<hv 2>%a@ @[<hov 2>fun x ->@ @[<hov 2>%a.to_jsoo@ @[<hov \
               1>(%a@ @[<hov 1>(%a.of_jsoo x)@])@]@]@]@]"
              pp_let_head
              ( var,
                fun fmt ->
                  Format.fprintf fmt "%a.jsoo ->@ %a.jsoo" format_to_module_name
                    input format_to_module_name output )
              format_to_module_name output To_ocaml.format_var var
              format_to_module_name input;
            `scope
              (var, body.scope_body_input_struct, body.scope_body_output_struct)
            :: acc)
          else acc)
  in
  List.rev acc

let export_code_items ppml ppi ctx modname exports =
  let pp_scope_typ fmt (i, o) =
    Format.fprintf fmt "%a.jsoo ->@ %a.jsoo" format_to_module_name (`Sname i)
      format_to_module_name (`Sname o)
  in
  let unit_args = function [(TLit TUnit, _)] -> true | _ -> false in
  let empty_input i =
    StructField.Map.is_empty (StructName.Map.find i ctx.ctx_structs)
  in
  if exports <> [] then
    Format.fprintf ppi "@,@,%a"
      (pp_list ~sep:"@," (fun fmt e ->
           match e with
           | `value (v, t) ->
             Format.fprintf fmt "@[<hov 2>val %a_jsoo :@ %a@]"
               To_ocaml.format_var v
               (format_typ ~code_item:true)
               t
           | `meth (v, lt, te) ->
             Format.fprintf fmt "@[<hov 2>val %a_jsoo :@ %a@]"
               To_ocaml.format_var v
               (format_typ ~code_item:true)
               (Mark.ghost (TArrow (lt, te)))
           | `scope (v, i, o) ->
             Format.fprintf fmt "@[<hov 2>val %a_jsoo :@ %a@]"
               To_ocaml.format_var v pp_scope_typ (i, o)))
      exports;
  pp [ppml; ppi] "@,@,%a@,@,type default = default_ct Js.t"
    (pp_class_type "default_ct" (fun fmt e ->
         match e with
         | `value (v, t) ->
           Format.fprintf fmt "@[<hov 2>method %a :@ %a@ Js.prop@]"
             format_method_var v
             (format_typ ~code_item:true)
             t
         | `meth (v, lt, te) when unit_args lt ->
           Format.fprintf fmt "@[<hov 2>method %a :@ %a@ Js.meth@]"
             format_method_var v
             (format_typ ~code_item:true)
             te
         | `meth (v, lt, te) ->
           Format.fprintf fmt "@[<hov 2>method %a :@ %a@ Js.meth@]"
             format_method_var v
             (format_typ ~code_item:true)
             (Mark.ghost (TArrow (lt, te)))
         | `scope (v, i, o) when empty_input i ->
           Format.fprintf fmt "@[<hov 2>method %a :@ %a.jsoo@ Js.meth@]"
             format_method_var v format_to_module_name (`Sname o)
         | `scope (v, i, o) ->
           Format.fprintf fmt "@[<hov 2>method %a :@ %a@ Js.meth@]"
             format_method_var v pp_scope_typ (i, o)))
    exports;
  let pp_method fmt (v, pp_args, pp_call) =
    Format.fprintf fmt
      "@[<hv 2>method %a%t =@ @[<hov 2>execute_or_throw_error@ @[<hov 2>(fun \
       () ->@ %a_jsoo@ %t)@]@]@]"
      format_method_var v pp_args To_ocaml.format_var v pp_call
  in
  Format.fprintf ppml "@,@,@[<v 2>let default : default =@,%a@]@,@,let () = %t"
    (pp_object (fun fmt e ->
         match e with
         | `value (v, _) ->
           Format.fprintf fmt "@[<hov 2>val mutable %a =@ %a_jsoo@]"
             format_method_var v To_ocaml.format_var v
         | `meth (v, lt, _) when unit_args lt ->
           pp_method fmt
             (v, ignore, fun fmt -> Format.fprintf fmt "(unit_to_jsoo ())")
         | `meth (v, lt, _) ->
           let args = numbered lt in
           pp_method fmt
             ( v,
               (fun fmt -> Format.fprintf fmt " %a" (pp_numbered_vars "x") args),
               fun fmt -> pp_numbered_vars "x" fmt args )
         | `scope (v, i, _) when empty_input i ->
           pp_method fmt
             ( v,
               ignore,
               fun fmt ->
                 Format.fprintf fmt "(%a.to_jsoo ())" format_to_module_name
                   (`Sname i) )
         | `scope (v, _, _) ->
           pp_method fmt
             ( v,
               (fun fmt -> Format.fprintf fmt " x"),
               fun fmt -> Format.fprintf fmt "x" )))
    exports
    (fun fmt ->
      match modname with
      | None -> Format.fprintf fmt "Js.export_all default"
      | Some m -> Format.fprintf fmt "Js.export \"%s\" default" m);
  Format.fprintf ppi "@,@,val default : default"

let reexport_used_modules ppml ppi used_modules =
  if used_modules <> [] then
    pp [ppml; ppi] "@,@,%a"
      (pp_list ~sep:"@," (fun fmt (modname, node) ->
           let info = ModuleName.get_info modname in
           Format.fprintf fmt "module %a_jsoo = %a%s" Uid.MarkedString.format
             info Uid.MarkedString.format info
             (if node.intf_id.is_external then "" else "_jsoo")))
      used_modules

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
  with_deferred_indent [ppml; ppi]
  @@ fun () ->
  pp [ppml; ppi]
    "@[<v>[%@%@%@ocaml.warning \"-4-26-27-32-33-34-37-41-42-69\"]@,\
     @,\
     open Js_of_ocaml@,\
     open Catala_runtime@,\
     open Catala_runtime_jsoo%a"
    (fun fmt o -> Option.iter (Format.fprintf fmt "@,open %s") o)
    modname_str;
  reexport_used_modules ppml ppi
    (ModuleName.Map.bindings p.decl_ctx.ctx_modules);
  format_ctx ~include_:true type_ordering ppml ppi p.decl_ctx modname;
  let exports = format_code_items ppml p.code_items in
  export_code_items ppml ppi p.decl_ctx modname_str exports;
  pp [ppml; ppi] "@]@."
