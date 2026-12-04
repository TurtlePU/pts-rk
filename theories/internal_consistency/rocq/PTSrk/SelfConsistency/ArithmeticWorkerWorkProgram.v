(** Count only the Replace/Apply/SubstituteForm worker calls. Every counted
    clause retains its actual source head and environment facts from the
    original hereditary model; a count cannot manufacture source success. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax
 ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticRelativeHornSyntax.
Module ArithmeticWorkerWorkProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.

Inductive operation:=Replace|Apply|Substitute.
Definition original op:=match op with
 |Replace=>ArithmeticHereditaryProgram.Replace|Apply=>ArithmeticHereditaryProgram.Apply
 |Substitute=>ArithmeticHereditaryProgram.SubstituteForm end.
Definition slot op:=ArithmeticHereditaryProgram.slot (original op).
Definition query op xs w:=invoke (slot op) (xs++[w]).
Definition source op xs:=ArithmeticHereditaryProgram.query (original op) xs.
Definition make op xs w rec ext:=ArithmeticHereditaryProgram.make_rule
 (query op xs w) rec (source op xs::ext) [].

Definition replace_sort:=make Replace
 [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] (Succ Zero) [] [].
Definition replace_variable:=make Replace
 [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] (Succ Zero) [] [].
Definition replace_binder tg:=make Replace
 [Var 0;Var 1;Var 2;binary tg (Var 3) (Var 4);binary tg (Var 5) (Var 6)]
 (Succ (Add (Var 8) (Var 9)))
 [query Replace [Var 0;Var 1;Var 2;Var 3;Var 5] (Var 8);
  query Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] (Var 9)]
 [ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [Var 2;Var 7]].
Definition replace_application:=make Replace
 [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7]
 (Succ (Add (Add (Var 8) (Var 9)) (Var 10)))
 [query Replace [Var 0;Var 1;Var 2;Var 3;Var 5] (Var 8);
  query Replace [Var 0;Var 1;Var 2;Var 4;Var 6] (Var 9);
  query Apply [Var 0;Var 1;Var 5;Var 6;Var 7] (Var 10)] [].
Definition apply_leaf tg:=make Apply
 [Var 0;Var 1;unary tg (Var 2);Var 3;binary TApp (unary tg (Var 2)) (Var 3)]
 (Succ Zero) [] [].
Definition apply_node tg:=make Apply
 [Var 0;Var 1;binary tg (Var 2) (Var 3);Var 4;binary TApp (binary tg (Var 2) (Var 3)) (Var 4)]
 (Succ Zero) [] [].
Definition apply_beta:=make Apply
 [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] (Succ (Var 6))
 [query Substitute [Var 0;Zero;Var 1;Var 3;Var 4;Var 5] (Var 6)] [].
Definition substitute:=make Substitute [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] (Succ (Var 7))
 [query Replace [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5] (Var 7)]
 [ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Push [Var 1;Var 2;Var 4;Var 6]].
Definition selected op:=match op with
 |Replace=>[replace_sort;replace_variable;replace_binder TPi;replace_binder TLam;replace_application]
 |Apply=>[apply_leaf TSort;apply_leaf TVar;apply_node TPi;apply_node TApp;apply_beta]
 |Substitute=>[substitute] end.
Definition all_operations:=[Replace;Apply;Substitute].
Definition program:=concat (map selected all_operations).
Lemma program_count : length program=11.
Proof. reflexivity. Qed.
End ArithmeticWorkerWorkProgram.
