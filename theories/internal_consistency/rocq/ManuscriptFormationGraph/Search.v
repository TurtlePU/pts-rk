(** Bounded physical-tree induction predicate. The subject, context and
    height ceiling are fixed when peeling a typing conversion. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require ProductRows.
From ManuscriptFormationHeight Require Depth.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticCallBounds ArithmeticSourcePremiseInduction
 ArithmeticSourceModelWitnesses ArithmeticContextInsertionSyntax ArithmeticDigitBounds ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation mapped:=RoundLogic.mapped.
Definition test e c j T h:=And(Eq j(ProductRows.goal e T))(And(Le h(e 8))(Depth.tree(e 2)(e 3)c h)).
Definition pattern:=test(fun i=>Var(4+i))(Var 2)(Var 3)(Var 0)(Var 1).
Definition allowed (e:env):=Add(e 0)(e 2).
Definition task e c j:=Imp(RoundLogic.locals 2(allowed e) pattern[c;j]e)(ProductRows.parts e).
Definition invariant:=task(fun i=>Var(2+i))(Var 1)(Var 0).
Lemma test_sub e c j T h s:subst_formula s(test e c j T h)=test(mapped(st s)e)(st s c)(st s j)(st s T)(st s h).
Proof. unfold test,ProductRows.goal,Depth.tree,Depth.row;cbn[subst_formula];
 rewrite ProductRows.tj_sub,ArithmeticContextInsertionSyntax.binary_subst,fact_subst;reflexivity. Qed.
Lemma fields e w c j:RoundLogic.call pattern(RoundLogic.front 2 w++[c;j])e=test e c j(w 0)(w 1).
Proof. unfold RoundLogic.call,pattern;rewrite test_sub;reflexivity. Qed.
Lemma task_sub e c j s:subst_formula s(task e c j)=task(mapped(st s)e)(st s c)(st s j).
Proof. unfold task;cbn[subst_formula];rewrite RoundLogic.locals_sub,ProductRows.parts_sub;reflexivity. Qed.
Lemma task_ren e c j f:rename_formula f(task e c j)=task(act f e)(rn f c)(rn f j).
Proof. unfold task;cbn[rename_formula];rewrite RoundLogic.locals_ren,ProductRows.parts_ren;reflexivity. Qed.
Lemma at_proof e c j:ArithmeticSourcePremiseInduction.result invariant e c j=task e c j.
Proof. unfold ArithmeticSourcePremiseInduction.result,invariant;rewrite task_sub;reflexivity. Qed.
Lemma bounded_invariant:bounded invariant.
Proof. unfold invariant,task;apply bounded_imp;[apply RoundLogic.locals_bounded|apply ProductRows.bounded_parts].
 unfold pattern,test,Depth.tree,Depth.row;repeat first[apply fact_bounded|apply bounded_and|constructor]. Qed.
Theorem read G e c j T h (I:derives G(task e c j))(row:derives G(fact(e 1)(Succ(e 0))Tree[c;j]))
 (eqj:derives G(Eq j(ProductRows.goal e T)))(cost:derives G(Le h(e 8)))(dep:derives G(Depth.tree(e 2)(e 3)c h)):
 derives G(ProductRows.parts e).
Proof.
 pose(full:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity G c)eqj row).
 assert(typefit:derives G(Le T(e 0))).
 { eapply transitive;[|exact(Workspace.field _ _ _ _ _ 1 full)].
   unfold ProductRows.goal,tj,unary;do 3(eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]);
   apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. }
 eapply imp_elim;[exact I|].
 pose(w:=fun i=>match i with 0=>T|_=>h end).
 eapply(RoundLogic.introduce G 2 _ pattern[c;j]e w).
 - intros [|[|i]] idx;try lia;eapply transitive;
   [exact typefit|apply ArithmeticAdditionCancellation.extend_right|exact(Workspace.field _ _ _ _ _ 1 dep)|apply ArithmeticDigitBounds.extend_left].
 - rewrite fields;exact(and_intro _ _ _ eqj(and_intro _ _ _ cost dep)).
Qed.
Theorem publish G e c j
 (use:forall J f T h,mv G J f->derives J(Eq(rn f j)(ProductRows.goal(act f e) T))->
  derives J(Le h(rn f(e 8)))->derives J(Depth.tree(rn f(e 2))(rn f(e 3))(rn f c)h)->
  derives J(ProductRows.parts(act f e))):derives G(task e c j).
Proof.
 apply imp_intro;eapply(RoundLogic.eliminate _ 2 _ pattern[c;j]e _ (here _ _)).
 intros J f m w fits input;rewrite ProductRows.parts_ren.
 cbn[map]in input;rewrite fields in input.
 apply(use J f (w 0)(w 1) ltac:(intros A d;apply m,under,d)
  (and_left _ _ _ input)(and_left _ _ _ (and_right _ _ _ input))(and_right _ _ _ (and_right _ _ _ input))).
Qed.
Print Assumptions read.
