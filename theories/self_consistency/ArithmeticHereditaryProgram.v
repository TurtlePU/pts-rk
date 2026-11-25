(** Literal finite graphs for normal-form hereditary replacement. Environments
    are finite lists encoded with the existing empty/extension constructors;
    they are not typing contexts. Shift and numeral decoding remain guarded
    facts of the original syntax model. Beta is available only at successor
    rank and calls substitution at its predecessor. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax
  ArithmeticCheckerProgram ArithmeticHornProofs ArithmeticRelativeHornSyntax.
Module ArithmeticHereditaryProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.
Inductive operation:=
| EnvGet
| EnvShift
| Identity
| Push
| Replace
| Apply
| SubstituteForm
| EnvScope.
Definition slot op:=match op with
|EnvGet=>Positive|EnvShift=>Natural|Identity=>Scope|Push=>Context
|Replace=>Shift|Apply=>Substitute|SubstituteForm=>Lookup|EnvScope=>Maximum end.
Definition query op xs:=invoke (slot op) xs.
Definition make_rule h rec ext tests:=Rule
  {|head:=h;premises:=rec++ext;guards:=tests|} (length rec).
Definition get_zero:=make_rule
  (query EnvGet [binary GExtend (Var 0) (Var 1);Zero;Var 1]) [] [] [].
Definition get_successor:=make_rule
  (query EnvGet [binary GExtend (Var 0) (Var 1);Succ (Var 2);Var 3])
  [query EnvGet [Var 0;Var 2;Var 3]] [] [].
Definition shift_empty:=make_rule
  (query EnvShift [atom GEmpty;atom GEmpty]) [] [] [].
Definition shift_extension:=make_rule
  (query EnvShift [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)])
  [query EnvShift [Var 0;Var 2]] [invoke Shift [Zero;Var 1;Var 3]] [].
Definition identity_empty:=make_rule (query Identity [Zero;atom GEmpty]) [] [] [].
Definition identity_extension:=make_rule
  (query Identity [Succ (Var 0);binary GExtend (Var 2) (unary TVar (nc 0))])
  [query Identity [Var 0;Var 1];query EnvShift [Var 1;Var 2]] [] [].
Definition push_zero:=make_rule
  (query Push [Zero;Var 0;Var 1;binary GExtend (Var 2) (Var 1)])
  [query Identity [Var 0;Var 2]] [] [].
Definition push_successor:=make_rule
  (query Push [Succ (Var 0);Var 1;Var 2;binary GExtend (Var 4) (unary TVar (nc 0))])
  [query Push [Var 0;Var 1;Var 2;Var 3];query EnvShift [Var 3;Var 4]] [] [].
Definition replace_sort:=make_rule
  (query Replace [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)])
  [] [invoke Scope [Var 1;unary TSort (Var 3)]] [].
Definition replace_variable:=make_rule
  (query Replace [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5])
  [query EnvGet [Var 2;Var 4;Var 5]] [invoke Natural [Var 3;Var 4]] [].
Definition replace_binder tag:=make_rule
  (query Replace [Var 0;Var 1;Var 2;binary tag (Var 3) (Var 4);binary tag (Var 5) (Var 6)])
  [query Replace [Var 0;Var 1;Var 2;Var 3;Var 5];query EnvShift [Var 2;Var 7];
   query Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6]] [] [].
Definition replace_application:=make_rule
  (query Replace [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7])
  [query Replace [Var 0;Var 1;Var 2;Var 3;Var 5];
   query Replace [Var 0;Var 1;Var 2;Var 4;Var 6];query Apply [Var 0;Var 1;Var 5;Var 6;Var 7]] [] [].
Definition apply_leaf tag:=make_rule
  (query Apply [Var 0;Var 1;unary tag (Var 2);Var 3;binary TApp (unary tag (Var 2)) (Var 3)]) [] [] [].
Definition apply_node tag:=make_rule
  (query Apply [Var 0;Var 1;binary tag (Var 2) (Var 3);Var 4;binary TApp (binary tag (Var 2) (Var 3)) (Var 4)]) [] [] [].
Definition apply_beta:=make_rule
  (query Apply [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5])
  [query SubstituteForm [Var 0;Zero;Var 1;Var 3;Var 4;Var 5]] [] [].
Definition substitute_form:=make_rule
  (query SubstituteForm [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5])
  [query Push [Var 1;Var 2;Var 4;Var 6];query Replace [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5]] [] [].
Definition scope_empty:=make_rule
  (query EnvScope [Var 0;Zero;atom GEmpty]) [] [] [].
Definition scope_extension:=make_rule
  (query EnvScope [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)])
  [query EnvScope [Var 0;Var 1;Var 2]] [invoke Scope [Var 0;Var 3]] [].
Definition selected op:=match op with
|EnvGet=>[get_zero;get_successor]|EnvShift=>[shift_empty;shift_extension]
|Identity=>[identity_empty;identity_extension]|Push=>[push_zero;push_successor]
|Replace=>[replace_sort;replace_variable;replace_binder TPi;replace_binder TLam;replace_application]
|Apply=>[apply_leaf TSort;apply_leaf TVar;apply_node TPi;apply_node TApp;apply_beta]
|SubstituteForm=>[substitute_form]|EnvScope=>[scope_empty;scope_extension] end.
Definition all_operations:=[EnvGet;EnvShift;Identity;Push;Replace;Apply;SubstituteForm;EnvScope].
Definition program:=concat (map selected all_operations).
Lemma program_count : length program=21.
Proof. reflexivity. Qed.
End ArithmeticHereditaryProgram.
Print Assumptions ArithmeticHereditaryProgram.program_count.
