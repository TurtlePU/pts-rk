(** Construct, in EA, the finite observation table that gives different
    answers on every encoded universe and the fresh variable. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFiniteSetActions ArithmeticOriginalModelExistence
 ArithmeticNumericConstructors ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticQuantifierBlocks
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticBoundedBlockMapping.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection.
From ManuscriptArithmeticTerminal Require Import ObserverRows SortObservation FreshTest.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

(** Keep the finite marker proof as a small expression over the written
    constructors. Expanding the quadratic polynomial at every pair would
    duplicate its input many times during de Bruijn renaming. *)
Inductive recipe :=
 | field | zero | number (n:nat) | token (t:tag)
 | plus (a b:recipe) | pair (a b:recipe)
 | one (t:tag) (x:recipe) | two (t:tag) (x y:recipe)
 | call1 (op:opcode) (x:recipe)
 | call2 (op:opcode) (x y:recipe)
 | call3 (op:opcode) (x y z:recipe)
 | call5 (op:opcode) (a b c d e:recipe).
Fixpoint emit i r := match r with
 | field=>i | zero=>Zero | number n=>nc n | token t=>atom t
 | plus a b=>Add (emit i a) (emit i b) | pair a b=>ArithmeticTreeCodes.pair_term (emit i a) (emit i b)
 | one t x=>unary t (emit i x) | two t x y=>binary t (emit i x) (emit i y)
 | call1 op x=>invoke op [emit i x] | call2 op x y=>invoke op [emit i x;emit i y]
 | call3 op x y z=>invoke op [emit i x;emit i y;emit i z]
 | call5 op a b c d e=>invoke op [emit i a;emit i b;emit i c;emit i d;emit i e]
 end.
Lemma literal_ren f c : rename_term f (literal c)=literal c.
Proof. induction c; cbn [literal]; [apply ArithmeticCallSyntax.numeral_rename|rewrite ArithmeticCallSyntax.pair_rename,IHc1,IHc2;reflexivity]. Qed.
Lemma action r i f : rename_term f (emit i r) = emit (rename_term f i) r.
Proof.
 induction r; cbn [emit]; try reflexivity; try (rewrite ArithmeticCallSyntax.invoke_rename; cbn [map]; solve [congruence]).
 - apply literal_ren.
 - apply ArithmeticCallSyntax.numeral_rename.
 - cbn [rename_term]; now rewrite IHr1,IHr2.
 - now rewrite ArithmeticCallSyntax.pair_rename,IHr1,IHr2.
 - now rewrite ArithmeticArgumentPruning.unary_rename,IHr.
 - now rewrite ArithmeticBinaryConstructors.binary_rename,IHr1,IHr2.
Qed.
Local Ltac parse x :=
 lazymatch x with
 | Var 0 => constr:(field) | Zero => constr:(zero) | nc ?n => constr:(number n)
 | atom ?t => constr:(token t)
 | unary ?t ?a => let u:=parse a in constr:(one t u)
 | binary ?t ?a ?b => let u:=parse a in let v:=parse b in constr:(two t u v)
 | ArithmeticTreeCodes.pair_term ?a ?b => let u:=parse a in let v:=parse b in constr:(pair u v)
 | Add ?a ?b => let u:=parse a in let v:=parse b in constr:(plus u v)
 | invoke ?op [?a] => let u:=parse a in constr:(call1 op u)
 | invoke ?op [?a;?b] => let u:=parse a in let v:=parse b in constr:(call2 op u v)
 | invoke ?op [?a;?b;?c] => let u:=parse a in let v:=parse b in let w:=parse c in constr:(call3 op u v w)
 | invoke ?op [?a;?b;?c;?d;?e] =>
   let u:=parse a in let v:=parse b in let w:=parse c in let y:=parse d in let z:=parse e in constr:(call5 op u v w y z)
 end.
Definition marker_budget : recipe.
Proof.
 let e:=eval lazy beta iota zeta delta [needed sample marker ignore_fields witness checked
    ObserverRows.lambda ObserverRows.app cons_args nil_args variable_zero at_zero
    in_head sort_leaf cons_domain ground nil_domain reserve priced sum fold_right
    list_rect list_rec list_ind length apply_fields ignored probe first_token world selected dummy] in (needed (Var 0)) in
 let r:=parse e in exact r.
Defined.
Lemma exact_budget i : needed i = emit i marker_budget.
Proof. reflexivity. Qed.
Lemma price_ren i f : rename_term f (needed i) = needed (rename_term f i).
Proof. rewrite !exact_budget; apply action. Qed.
