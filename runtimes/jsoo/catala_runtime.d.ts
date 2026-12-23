export type Unit = { [key: string]: never };
export type Integer = number | string;
export type Decimal = number | string;
export type Money = number | string;
export type Date = string;
export type Duration = { years?: number; months?: number; days?: number };
export type Position = { line: number; character: number };

export type CodeLocation = {
  file: string;
  start: Position;
  end: Position;
  law_headings?: string[];
};

export type Optional<T> = "Absent" | { Present: T };

export type IdentDecl = { name: string; decl_pos: CodeLocation };

export type TraceKind =
  | ({ kind: "scope_call" } & IdentDecl)
  | ({
      kind: "scope_var";
      input: "no_input" | "only_input" | "reentrant";
      output: boolean;
    } & IdentDecl)
  | ({ kind: "local_var" } & IdentDecl)
  | { kind: "local_tup"; names: IdentDecl[] }
  | ({ kind: "function_call" } & IdentDecl)
  | { kind: "branch_condition" }
  | { kind: "if_branching" }
  | { kind: "match_branching"; constructor: string }
  | { kind: "assertion" }
  | {
      kind: "exception";
      label?: string;
      pos?: CodeLocation;
      var?: { name: string; pos: CodeLocation };
      cons_pos: CodeLocation;
    }
  | {
      kind: "error";
      type: string;
      related_pos?: CodeLocation[];
      message: string;
    };

export type TraceElement = {
  element: TraceKind;
  pos: CodeLocation;
  value?: unknown;
  trace?: TraceElement[];
};

export declare const eventsManager: {
  resetTrace(): void;
  retrieveTrace(): TraceElement[];
};
