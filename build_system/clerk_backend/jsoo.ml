(* This file is part of the Catala build system, a specification language for
   tax and social benefits computation rules. Copyright (C) 2026 Inria

   Licensed under the Apache License, Version 2.0 (the "License"); you may not
   use this file except in compliance with the License. You may obtain a copy of
   the License at

   http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS, WITHOUT
   WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the
   License for the specific language governing permissions and limitations under
   the License. *)

open Clerk_utils
open Catala_utils

let catala_flags_jsoo = Var.make_vector "CATALA_FLAGS_JSOO"
let runtime_jsoo = Var.make_scalar "CATALA_RUNTIME_JSOO"

module Spec : Sig.Spec = struct
  open Var.Op
  open File
  module Nj = Ninja_utils

  let name = "jsoo"
  let opt_in = true
  let src_extensions = ["ml"; "mli"]
  let module_extensions = ["mli"]
  let obj_extension = "ml"
  let all_obj_extensions = ["ml"]
  let stdlib_subdir = ""

  let js_implementation filename =
    match Common.extern_src ~filename ~name ~ext:"js" ~missing:[] with
    | f, [] -> Some f
    | _ -> None

  let external_copy item =
    let catala_src = Nj.Expr.Word (!Var.tdir / !Var.src) in
    let output ext =
      Nj.Expr.Word (Common.external_output ~name ~stdlib_subdir item ext)
    in
    match js_implementation item.Scan.file_name with
    | Some js when not item.is_stdlib ->
      List.to_seq
        [
          Nj.build "copy" ~inputs:[Word js] ~outputs:[output "js"];
          Nj.build "catala-binding-jsoo" ~inputs:[catala_src]
            ~implicit_in:[output "js"; !!Var.catala_exe]
            ~outputs:[output "ml"]
            ~implicit_out:[output "mli"];
        ]
    | _ ->
      List.to_seq src_extensions
      |> Seq.map (fun ext ->
          let src, _missing =
            Common.extern_src ~filename:item.file_name ~name:Ocaml.name ~ext
              ~missing:[]
          in
          Nj.build "copy" ~implicit_in:[catala_src] ~inputs:[Word src]
            ~outputs:[output ext])

  let missing_externals filename =
    match js_implementation filename with
    | Some _ -> []
    | None -> Common.missing_externals ~name:Ocaml.name ~src_extensions filename

  let runtime_dir : File.t Lazy.t =
    lazy
      (let runtimes = Lazy.force Poll.runtime_dir in
       if Lazy.force Poll.catala_source_tree_root = None then
         dirname (dirname runtimes) / "catala-js" / "runtime" / name
       else runtimes / name)

  let var_defs
      ~config
      ~autotest
      ~use_default_flags
      ~test_flags
      ~include_dirs:_
      ~trace =
    let catala_flags =
      Flags.catala_backend_flags ~autotest ~use_default_flags ~test_flags
        ~accepts_closure_conversion:true ~trace
    in
    let def v x = Var.def ~overrides:config.Clerk_cli.file.variables v x in
    [def catala_flags_jsoo catala_flags; def runtime_jsoo runtime_dir]

  let[@ocamlformat "disable"] rules =
    let catala_rule rule command =
      Nj.rule rule
        ~command:[!!Var.catala_exe; Nj.Expr.Word command;
                  !!Var.catala_flags; !!catala_flags_jsoo; !!Var.catala_includes;
                  Nj.Expr.Word "-o"; !!Var.output; Nj.Expr.Word "--"; !!Var.input]
        ~description:[Nj.Expr.Word "<catala>"; Nj.Expr.Word command; Nj.Expr.Word "⇒"; !!Var.output]
    in
    [
      catala_rule "jsoo-catala-ocaml" "ocaml";
      catala_rule "catala-jsoo" "jsoo";
      catala_rule "catala-binding-jsoo" "binding-jsoo";
    ]

  let runtime_declarations = "catala_runtime.d.ts"

  let build_runtime ~config:_ ~stdbase =
    let declarations = stdbase / name / runtime_declarations in
    [
      Nj.build "phony"
        ~inputs:[Word declarations; !!Var.catala_exe]
        ~outputs:[Word "@jsoo/runtime/src"; Word "@jsoo/runtime/obj"];
      Nj.build "copy"
        ~inputs:[Word (!runtime_jsoo / runtime_declarations)]
        ~outputs:[Word declarations];
    ]

  let catala ?vars ~is_stdlib:_ ~inputs ~implicit_in ~has_scope_tests:_ =
    let interface = Common.target ~name "_jsoo.ml" in
    List.to_seq
      [
        Nj.build "catala-jsoo" ?vars ~inputs ~implicit_in ~outputs:[interface]
          ~implicit_out:
            [Common.target ~name "_jsoo.mli"; Common.target ~name "d.ts"];
        Nj.build "jsoo-catala-ocaml" ?vars ~inputs
          ~implicit_in:(interface :: implicit_in)
          ~outputs:[Common.target ~name "ml"]
          ~implicit_out:[Common.target ~name "mli"];
      ]

  let build_object _ = Seq.empty

  let installed_suffixes =
    [".ml"; ".mli"; "_jsoo.ml"; "_jsoo.mli"; ".d.ts"; ".js"]

  let module_files ~config ~info target =
    let build_dir = config.Clerk_cli.file.global.build_dir in
    List.concat_map
      (fun mname ->
        let item =
          (String.Map.find mname info.Module_graph.modules_map)
            .Module_graph.item
        in
        let base = Scan.target_basename item in
        let dir =
          if item.Scan.is_stdlib then build_dir / Scan.libcatala / name
          else
            (if Filename.is_relative item.file_name then
               build_dir / item.file_name
             else item.file_name)
            /../ name
        in
        List.filter_map
          (fun suffix -> File.check_file (dir / (base ^ suffix)))
          installed_suffixes)
      target.Clerk_config.tmodules

  let rec dependency_targets ~info acc target =
    if
      List.exists
        (fun t -> t.Clerk_config.tname = target.Clerk_config.tname)
        acc
    then acc
    else
      List.fold_left
        (fun acc dep ->
          dependency_targets ~info acc
            (String.Map.find dep info.Module_graph.targets_map))
        (target :: acc) target.dependencies

  let pp_public_name ~config fmt tname =
    match config.Clerk_cli.file.global.project_name with
    | None -> ()
    | Some project -> Format.fprintf fmt "@,(public_name %s.%s)" project tname

  let write_library_def ~config ~dir ~libraries target =
    let js_files =
      Sys.readdir dir
      |> Array.to_list
      |> List.filter (fun f -> Filename.check_suffix f ".js")
      |> List.sort String.compare
    in
    with_formatter_of_file (dir / "dune")
    @@ fun fmt ->
    Format.fprintf fmt
      "@[<v 1>(library@,\
       (name %s)%a@,\
       (wrapped false)@,\
       (flags (:standard -w -a))@,\
       (library_flags (-linkall))@,\
       (preprocess (pps js_of_ocaml-ppx))@,\
       (libraries @[<hov>%a@])%t)@]@."
      (String.to_id target.Clerk_config.tname)
      (pp_public_name ~config) target.tname
      (Format.pp_print_list ~pp_sep:Format.pp_print_space Format.pp_print_string)
      (["catala-js.runtime_jsoo"; "js_of_ocaml"] @ libraries)
      (fun fmt ->
        if js_files <> [] then
          Format.fprintf fmt "@,(js_of_ocaml (javascript_files @[<hov>%a@]))"
            (Format.pp_print_list ~pp_sep:Format.pp_print_space
               Format.pp_print_string)
            js_files)

  let write_executable_def ~config ~info ~dir target =
    let js_dir = dir / "js" in
    let exe = String.to_id target.Clerk_config.tname ^ "_js" in
    ensure_dir js_dir;
    with_out_channel (js_dir / (exe ^ ".ml")) ignore;
    with_formatter_of_file (js_dir / "dune") (fun fmt ->
        Format.fprintf fmt
          "@[<v 1>(executable@,(name %s)@,(modes js)@,(libraries %s))@]@." exe
          (String.to_id target.tname));
    List.iter
      (fun t ->
        List.iter
          (fun src ->
            if Filename.check_suffix src ".d.ts" then copy_in ~src ~dir:js_dir)
          (module_files ~config ~info t))
      (dependency_targets ~info [] target);
    copy_in
      ~src:
        (config.Clerk_cli.file.global.build_dir
        / Scan.libcatala
        / name
        / runtime_declarations)
      ~dir:js_dir

  let install_target ~config ~info target =
    let dir =
      config.Clerk_cli.file.global.target_dir / name / target.Clerk_config.tname
    in
    if target.tname <> Module_graph.stdlib_target_name then remove dir;
    ensure_dir dir;
    List.iter (fun src -> copy_in ~src ~dir) (module_files ~config ~info target);
    write_library_def ~config ~dir
      ~libraries:(List.map String.to_id target.dependencies)
      target;
    if target.tname <> Module_graph.stdlib_target_name then
      write_executable_def ~config ~info ~dir target

  let install_runtime ~config =
    let dir =
      config.Clerk_cli.file.global.target_dir
      / name
      / Module_graph.stdlib_target_name
    in
    remove dir;
    ensure_dir dir

  let write_project_def ~config ~info:_ =
    with_out_channel
      (config.Clerk_cli.file.global.target_dir / name / "dune-project")
    @@ fun oc ->
    Printf.fprintf oc "(lang dune 3.13)\n";
    match config.Clerk_cli.file.global.project_name with
    | None -> ()
    | Some p -> Printf.fprintf oc "(name %s)\n(package (name %s))\n" p p

  let unsupported () =
    Message.error
      "Running Catala programs is not supported by the @{<cyan>jsoo@} backend: \
       use @{<yellow>clerk build@} and build the generated dune project \
       instead."

  let linking_command ~build_dir:_ ~var_bindings:_ _ _ _ = unsupported ()

  let run_artifact
      ~config:_
      ~var_bindings:_
      ~test:_
      ~trace:_
      ?scope:_
      ?quiet:_
      _ =
    unsupported ()
end

include Common.Make_backend (Spec)
