(* This file is part of the Catala compiler, a specification language for tax
   and social benefits computation rules. Copyright (C) 2020 Inria, contributor:
   Emile Rolley <emile.rolley@tuta.io>.

   Licensed under the Apache License, Version 2.0 (the "License"); you may not
   use this file except in compliance with the License. You may obtain a copy of
   the License at

   http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS, WITHOUT
   WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the
   License for the specific language governing permissions and limitations under
   the License. *)

(** A {{:http://ocsigen.org/js_of_ocaml/latest/manual/overview} js_of_ocaml}
    wrapper around the {!module: Runtime}. *)

open Js_of_ocaml
open Catala_runtime

type unit_jsoo = Js.Unsafe.any

val unit_to_jsoo : unit -> unit_jsoo
val unit_of_jsoo : unit_jsoo -> unit

type bool_jsoo = bool Js.t

val bool_to_jsoo : bool -> bool_jsoo
val bool_of_jsoo : bool_jsoo -> bool

type integer_jsoo = Js.Unsafe.any

val integer_to_jsoo : integer -> integer_jsoo
val integer_of_jsoo : integer_jsoo -> integer

type decimal_jsoo = Js.Unsafe.any

val decimal_to_jsoo : decimal -> decimal_jsoo
val decimal_of_jsoo : decimal_jsoo -> decimal

type money_jsoo = Js.Unsafe.any

val money_to_jsoo : money -> money_jsoo
val money_of_jsoo : money_jsoo -> money

type date_jsoo = Dates_calc_jsoo.date_jsoo

val date_to_jsoo : date -> date_jsoo
val date_of_jsoo : date_jsoo -> date

type date_rounding_jsoo = Dates_calc_jsoo.date_rounding_jsoo

val date_rounding_to_jsoo : date_rounding -> date_rounding_jsoo
val date_rounding_of_jsoo : date_rounding_jsoo -> date_rounding

type duration_jsoo = Dates_calc_jsoo.period_jsoo

val duration_to_jsoo : duration -> duration_jsoo
val duration_of_jsoo : duration_jsoo -> duration

module Optional : sig
  include module type of struct
    include Catala_runtime.Optional
  end

  type 'a jsoo = Js.Unsafe.any

  val to_jsoo : ('a -> 'a_jsoo) -> 'a t -> 'a_jsoo jsoo
  val of_jsoo : ('a_jsoo -> 'a) -> 'a_jsoo jsoo -> 'a t
end

val external_to_jsoo : 'a Value.ty -> 'a -> Js.Unsafe.any
val external_of_jsoo : pos:code_location -> 'a Value.ty -> Js.Unsafe.any -> 'a

module JsExternalType (_ : sig
  val name : string
  val implementation : Js.Unsafe.any
end) : CatalaType with type t = Js.Unsafe.any

type io_input_jsoo = Js.js_string Js.t

val io_input_to_jsoo : io_input -> io_input_jsoo
val io_input_of_jsoo : io_input_jsoo -> io_input

class type io_log_ct = object
  method io_input_ : io_input_jsoo Js.prop
  method io_output_ : bool Js.t Js.prop
end

type io_log_jsoo = io_log_ct Js.t

val io_log_to_jsoo : io_log -> io_log_jsoo
val io_log_of_jsoo : io_log_jsoo -> io_log

class type position_ct = object
  method line : int Js.prop
  method character : int Js.prop
end

class type code_location_ct = object
  method file : Js.js_string Js.t Js.prop
  method start : position_ct Js.t Js.prop
  method end_ : position_ct Js.t Js.prop
  method law_headings_ : Js.js_string Js.t Js.js_array Js.t Js.optdef Js.prop
end

type code_location_jsoo = code_location_ct Js.t

val code_location_to_jsoo : code_location -> code_location_jsoo
val code_location_of_jsoo : code_location_jsoo -> code_location

type error_jsoo = Js.js_string Js.t

val error_to_jsoo : error -> error_jsoo
val error_of_jsoo : error_jsoo -> error

class type event_manager = object
  method resetTrace : unit Js.meth
  (** Reset the registered trace. *)

  method retrieveTrace : Js.Unsafe.any Js.meth
  (** Returns the trace as a JSON value. *)
end

val event_manager : event_manager Js.t
(** JS object usable to retrieve and reset trace. *)

val execute_or_throw_error : (unit -> 'a) -> 'a
(** [execute_or_throw_error f] calls [f ()] and propagates the
    {!Catala_runtime.NoValue}, {!Catala_runtime.Conflict}
    {!Catala_runtime.AssertionFailed} exceptions by raising a JS error if
    needed.*)
