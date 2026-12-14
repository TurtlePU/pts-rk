(** Physical binder clauses, with the original child order and grade registers. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require RuleGraph CutPlan CutCodomain CutAppDescent.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticPairDeductions ArithmeticCallBounds ArithmeticContextInsertionSyntax ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Inductive kind:=product|abstraction|product_eq|abstraction_eq.
Definition rule k:=match k with product=>RuleGraph.product|abstraction=>RuleGraph.abstraction|product_eq=>RuleGraph.product_eq|abstraction_eq=>RuleGraph.lambda_eq end.
Definition last_term k:=match k with product=>5|abstraction=>6|product_eq=>7|abstraction_eq=>8 end.
Definition inner_start k:=match k with product|abstraction=>5|_=>6 end.
Definition dom_grade k:=S(last_term k).
Definition fam_grade k:=S(dom_grade k).
Definition final_grade k:=last_term k+6.
Definition last k:=match k with product=>11|abstraction=>10|product_eq=>13|abstraction_eq=>12 end.
Definition image_regs k (a w:env) m dm (im:env):env:=fun i=>match i with
 |0=>w 2|1=>w 3|2=>m|3=>dm|S(S(S(S _)))=>if Nat.leb i(last_term k) then im i else if Nat.leb i(last k) then a i else Zero end.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation fit G t W:=(derives G(Le t W)).
Lemma signed_fields G W R c d D l r A (row:derives G(fact R(Succ W)Tree[c;ej d D l r A])):
 (fit G d W*fit G D W)%type.
Proof.
 pose(upper:=Workspace.field _ _ _ _ _ 1 row).
 pose(pairL:=fun a b=>ArithmeticCallBounds.forget_successor G _ _(ArithmeticPairDeductions.left_bound G a b)).
 pose(pairR:=fun a b=>ArithmeticCallBounds.forget_successor G _ _(ArithmeticPairDeductions.right_bound G a b)).
 split;eapply transitive;[|exact upper| |exact upper];unfold ej,unary;
 repeat first[apply pairL|eapply transitive;[|apply pairR]].
Qed.
Theorem inner_fields G k e v ps a D (cx:derives G(Eq(a 1)D))
 (kids:CutPlan.source_children G e v ps(RuleGraph.kids(rule k)a)):
 (fit G(a 3)(e 1)*fit G(ext D(a 4))(e 1))%type.
Proof.
 destruct k;pose(h:=fst(kids 1 ltac:(cbn;lia))).
 1,2:pose(bounds:=fst(CutCodomain.label_fields _ _ _ _ _ _ _ _ h)).
 3,4:pose(bounds:=signed_fields _ _ _ _ _ _ _ _ _ h).
 all:split;[exact(fst bounds)|eapply left_equality;[apply ArithmeticBinaryConstructors.binary_equal;[exact cx|apply eq_reflexivity]|exact(snd bounds)]].
Qed.
Print Assumptions inner_fields.
