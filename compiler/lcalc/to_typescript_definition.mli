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

(** Generates the TypeScript declaration file ([.d.ts]) describing the values
    exported by the Js_of_ocaml interface of a Catala program. *)

open Catala_utils
open Shared_ast

val format_program :
  File.t option ->
  Format.formatter ->
  'm Ast.program ->
  TypeIdent.t list ->
  unit
(** [format_program output_file fmt p type_ordering] prints the TypeScript
    declarations of the Js_of_ocaml interface of [p]. Other modules are imported
    from ["./<Module>"] and the runtime types from ["./catala_runtime"]. *)
