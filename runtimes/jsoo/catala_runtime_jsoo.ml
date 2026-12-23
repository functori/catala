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

open Js_of_ocaml
open Catala_runtime

type unit_jsoo = Js.Unsafe.any

let unit_to_jsoo () = Js.Unsafe.obj [||]
let unit_of_jsoo (_ : unit_jsoo) = ()

type bool_jsoo = bool Js.t

let bool_to_jsoo = Js.bool
let bool_of_jsoo = Js.to_bool

let js_number_to_string (js : Js.Unsafe.any) =
  Js.to_string (Js.Unsafe.coerce js : Js.number Js.t)##toString

let js_bigint_to_string (js : Js.Unsafe.any) =
  Js.to_string (Js.Unsafe.coerce js)##toString

let fits_in_js_number z = Z.numbits z <= 53

type integer_jsoo = Js.Unsafe.any

let integer_to_jsoo z =
  if fits_in_js_number z then
    Js.Unsafe.inject (Js.number_of_float (Z.to_float z))
  else Js.Unsafe.inject (Js.string (Z.to_string z))

let integer_of_jsoo js =
  match Js.to_string (Js.typeof js) with
  | "string" -> Z.of_string (Js.to_string (Js.Unsafe.coerce js))
  | "number" -> Z.of_float (Js.float_of_number (Js.Unsafe.coerce js))
  | "bigint" -> Z.of_string (js_bigint_to_string js)
  | s -> failwith (Format.sprintf "%S cannot be converted to integer" s)

type decimal_jsoo = Js.Unsafe.any

let decimal_to_jsoo q =
  if Z.equal (Q.den q) Z.one && fits_in_js_number (Q.num q) then
    Js.Unsafe.inject (Js.number_of_float (Z.to_float (Q.num q)))
  else Js.Unsafe.inject (Js.string (Q.to_string q))

let decimal_of_jsoo js =
  match Js.to_string (Js.typeof js) with
  | "string" -> Q.of_string (Js.to_string (Js.Unsafe.coerce js))
  | "number" -> Q.of_string (js_number_to_string js)
  | "bigint" -> Q.of_string (js_bigint_to_string js)
  | s -> failwith (Format.sprintf "%S cannot be converted to decimal" s)

type money_jsoo = Js.Unsafe.any

let money_to_jsoo z =
  if fits_in_js_number z then
    Js.Unsafe.inject (Js.number_of_float (Z.to_float z /. 100.))
  else
    let units, cents = Z.ediv_rem (Z.abs z) (Z.of_int 100) in
    Js.Unsafe.inject
      (Js.string
         (Printf.sprintf "%s%s.%02d"
            (if Z.sign z < 0 then "-" else "")
            (Z.to_string units) (Z.to_int cents)))

let money_of_jsoo js =
  match Js.to_string (Js.typeof js) with
  | "string" | "number" | "bigint" -> money_of_decimal (decimal_of_jsoo js)
  | s -> failwith (Format.sprintf "%S cannot be converted to money" s)

type date_jsoo = Dates_calc_jsoo.date_jsoo

let date_to_jsoo = Dates_calc_jsoo.date_to_jsoo
let date_of_jsoo = Dates_calc_jsoo.date_of_jsoo

type date_rounding_jsoo = Dates_calc_jsoo.date_rounding_jsoo

let date_rounding_to_jsoo = Dates_calc_jsoo.date_rounding_to_jsoo
let date_rounding_of_jsoo = Dates_calc_jsoo.date_rounding_of_jsoo

type duration_jsoo = Dates_calc_jsoo.period_jsoo

let duration_to_jsoo = Dates_calc_jsoo.period_to_jsoo
let duration_of_jsoo = Dates_calc_jsoo.period_of_jsoo

module Optional = struct
  include Optional

  type 'a jsoo = Js.Unsafe.any

  let to_jsoo a_to_jsoo x : _ jsoo =
    match x with
    | Absent -> Js.Unsafe.inject (Js.string "Absent")
    | Present a -> Js.Unsafe.obj [| "Present", Js.Unsafe.inject (a_to_jsoo a) |]

  let has_own_property (js : Js.Unsafe.any) key =
    Js.to_bool
      (Js.Unsafe.meth_call js "hasOwnProperty"
         [| Js.Unsafe.inject (Js.string key) |])

  let is_empty_object_js : Js.Unsafe.any =
    Js.Unsafe.js_expr
      "(function (o) { return !Array.isArray(o) && Object.keys(o).length === \
       0; })"

  let is_empty_object (js : Js.Unsafe.any) : bool Js.t =
    Js.Unsafe.fun_call is_empty_object_js [| js |]

  let identity_js : Js.Unsafe.any =
    Js.Unsafe.js_expr "(function (x) { return x; })"

  let of_any (js : Js.Unsafe.any) = Js.Unsafe.fun_call identity_js [| js |]

  let of_jsoo a_of_jsoo (js : _ jsoo) =
    if Js.Unsafe.equals js Js.null then Absent
    else
      match Js.to_string (Js.typeof js) with
      | "string" when Js.to_string (Js.Unsafe.coerce js) = "Absent" -> Absent
      | "object" when has_own_property js "Present" ->
        Present (a_of_jsoo (Js.Unsafe.get js "Present"))
      | "object" when has_own_property js "Absent" -> Absent
      | "object" when Js.to_bool (is_empty_object js) -> Absent
      | _ -> Present (a_of_jsoo (of_any js))
end

let json_parse s : Js.Unsafe.any = Js._JSON##parse (Js.string s)

let json_stringify (js : Js.Unsafe.any) =
  if Js.Unsafe.equals js Js.null then "null"
  else Js.to_string (Js._JSON##stringify js)

let external_to_jsoo ty v = json_parse (Json.runtime_value (Value.embed ty v))
let external_of_jsoo ~pos ty js = Value.from_json ty pos (json_stringify js)

module JsExternalType (S : sig
  val name : string
  val implementation : Js.Unsafe.any
end) =
ExternalType (struct
  type t = Js.Unsafe.any

  let name = S.name

  let user_function fname =
    if Js.Unsafe.equals S.implementation Js.null then None
    else
      let f = Js.Unsafe.get S.implementation fname in
      if Js.Unsafe.equals f Js.null then None else Some f

  let to_json = json_stringify

  let from_json pos s =
    try json_parse s
    with Js_error.Exn _ ->
      raise
        (Error
           ( AssertionFailed,
             [pos],
             Some (Printf.sprintf "Invalid JSON input for type %s" name) ))

  let equal _pos t1 t2 =
    match user_function "equal" with
    | Some f -> Js.to_bool (Js.Unsafe.fun_call f [| t1; t2 |])
    | None -> String.equal (to_json t1) (to_json t2)

  let compare pos t1 t2 =
    match user_function "compare" with
    | Some f ->
      Float.compare (Js.float_of_number (Js.Unsafe.fun_call f [| t1; t2 |])) 0.
    | None ->
      raise
        (Error
           ( UncomparableValues,
             [pos],
             Some
               (Printf.sprintf
                  "No comparison function was provided for the external type %s"
                  name) ))

  let print t =
    match user_function "print" with
    | Some f -> Js.to_string (Js.Unsafe.fun_call f [| t |])
    | None -> to_json t
end)

type io_input_jsoo = Js.js_string Js.t

let io_input_to_jsoo x =
  Js.string
  @@
  match x with
  | NoInput -> "NoInput"
  | OnlyInput -> "OnlyInput"
  | Reentrant -> "Reentrant"

let io_input_of_jsoo js =
  match Js.to_string js with
  | "NoInput" -> NoInput
  | "OnlyInput" -> OnlyInput
  | "Reentrant" -> Reentrant
  | s -> invalid_arg (Format.sprintf "unknown case in enum: %S" s)

class type io_log_ct = object
  method io_input_ : io_input_jsoo Js.prop
  method io_output_ : bool Js.t Js.prop
end

type io_log_jsoo = io_log_ct Js.t

let io_log_to_jsoo x =
  object%js
    val mutable io_input_ = io_input_to_jsoo x.io_input
    val mutable io_output_ = Js.bool x.io_output
  end

let io_log_of_jsoo js =
  {
    io_input = io_input_of_jsoo js##.io_input_;
    io_output = Js.to_bool js##.io_output_;
  }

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

let position_to_jsoo line character : position_ct Js.t =
  object%js
    val mutable line = line
    val mutable character = character
  end

let code_location_to_jsoo (pos : code_location) : code_location_jsoo =
  object%js
    val mutable file = Js.string pos.filename
    val mutable start = position_to_jsoo pos.start_line pos.start_column
    val mutable end_ = position_to_jsoo pos.end_line pos.end_column

    val mutable law_headings_ =
      if pos.law_headings = [] then Js.undefined
      else
        Js.def
          (Array.of_list pos.law_headings |> Array.map Js.string |> Js.array)
  end

let code_location_of_jsoo (jpos : code_location_jsoo) : code_location =
  {
    filename = Js.to_string jpos##.file;
    start_line = jpos##.start##.line;
    start_column = jpos##.start##.character;
    end_line = jpos##.end_##.line;
    end_column = jpos##.end_##.character;
    law_headings =
      Js.Optdef.case jpos##.law_headings_
        (fun () -> [])
        (fun a -> Js.to_array a |> Array.map Js.to_string |> Array.to_list);
  }

type error_jsoo = Js.js_string Js.t

let error_to_jsoo e = Js.string (error_to_string e)
let error_of_jsoo js = error_of_string (Js.to_string js)

class type event_manager = object
  method resetTrace : unit Js.meth
  method retrieveTrace : Js.Unsafe.any Js.meth
end

let event_manager : event_manager Js.t =
  object%js (_self)
    method resetTrace = reset_trace ()

    method retrieveTrace =
      let trace = retrieve_trace () in
      let trace_s = Json.trace trace in
      Js.(_JSON##parse (string trace_s))
  end

let execute_or_throw_error f =
  try f ()
  with Error _ as exc ->
    let error = new%js Js.error_constr (Js.string (Printexc.to_string exc)) in
    error##.name := Js.string "CatalaError";
    Js_error.raise_ (Js_error.of_error error)

let () =
  Js.export_all
    object%js
      val eventsManager = event_manager
    end
