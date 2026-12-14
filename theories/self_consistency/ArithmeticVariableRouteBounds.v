(** Funding variable origins and their selecting substitutions. The
    replacement and both source/output fields are bounded by the actual
    positive raw and copy observers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticRankedCompactRows ArithmeticLiftedPassProgram ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteObservers ArithmeticOccurrenceRouteInduction ArithmeticOccurrenceWordSuffix ArithmeticVariableRouteSyntax ArithmeticRankedOccurrenceInduction ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticVariableRouteBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticVariableRouteSyntax.ArithmeticVariableRouteSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation var:=(unary TVar).
Local Abbreviation common:=ArithmeticOccurrenceRouteObservers.with_data.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation append:=ArithmeticOccurrenceRoutes.append.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation matches:=ArithmeticOccurrenceWordSuffix.matches.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation pass:=ArithmeticLiftedPassProgram.fact.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let x:=constr:(and_right _ _ _ A) in get x].
Definition seed (p:fs):=common p (And (Eq (p 15)(var(p 17)))(And (Le (p 17)(p 0))(Le(p 14)(p 12)))).
Lemma seed_ren p f:rename_formula f (seed p)=seed (ren f p).
Proof. unfold seed;rewrite ArithmeticOccurrenceRouteObservers.data_ren;cbn [rename_formula];rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma seed_sub p f:subst_formula f (seed p)=seed (sub f p).
Proof. unfold seed;rewrite ArithmeticOccurrenceRouteObservers.data_sub;cbn [subst_formula];rewrite ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma seed_ext p q (E:forall i,p i=q i):seed p=seed q.
Proof. unfold seed;repeat rewrite E;apply ArithmeticOccurrenceRouteObservers.data_ext;exact E. Qed.
Definition setup:=ArithmeticRankedOccurrenceInduction.Motive (fun p _ _ _ _ _ _=>seed p)
 (fun _ _ _ _ _ _ _=>ltac:(apply ArithmeticOccurrenceRouteObservers.data_bounded;repeat constructor))(fun p q d n t l g h E=>seed_ext p q E)(fun p d n t l g h f=>seed_ren p f)(fun p d n t l g h f=>seed_sub p f).
Definition keep G p d w n u a c (B:derives G (Le c (p 0)))(N:derives G (Le n (p 12)))(E:derives G (Eq u (var c)))(L:derives G (Eq a (p 16))):derives G (output p d w n u a).
Proof. eapply (pack G false p d w n u a (fun _=>c));[intros;exact B|apply and_intro;[exact E|apply and_intro;assumption]]. Defined.
Definition start G p (M:derives G (seed p)):derives G (output p Zero Zero (p 14)(p 15)(p 16)).
Proof. eapply keep;[get M|get M|get M|apply eq_reflexivity]. Defined.
Definition code_bound G u v W (E:derives G (Eq u (var v)))(B:derives G (Le u W)):derives G (Le v W).
Proof. eapply (transitive G v (var v));[apply ArithmeticRankedCompactRows.right_small|eapply left_equality;[exact E|exact B]]. Defined.
Definition update (s:fs) len word (i:nat):=match i with 7=>len|8=>word|_=>s i end.
Definition packet G p d w n u a s len word (B:forall i,i<7->derives G (Le(s i)(p 0)))(P:derives G (prefix p s))(W:derives G (matches (width(p 12))(Succ(s 0))(append(width(p 12))(s 0)(s 1)(s 4)(s 5)(s 6))len word d w))(T:derives G (Le len d))(V:derives G (live p (p 12)len word (s 2)(s 5)(s 6)n u a)):derives G (output p d w n u a).
Proof. eapply (pack G true p d w n u a (update s len word));[|apply and_intro;[exact P|apply and_intro;[exact W|apply and_intro;[exact T|exact V]]]].
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ V))) as row;intros i h;change (i<9) in h;destruct (lt_dec i 7) as [old|more].
 - replace (update s len word i) with (s i) by (unfold update;do 7 (destruct i as [|i];[reflexivity|]);lia);apply B;exact old.
 - destruct (Nat.eq_dec i 7) as [->|other];[|assert (i=8) as -> by lia];apply reflects;first [exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 1 row)|exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 2 row)].
Defined.
Definition swept G p d w n u a s u' a' (M:derives G (seed p))(H:derives G (Le(Succ d)(p 13)))(B:forall i,i<ar true->derives G (Le(s i)(p 0)))(S:derives G (selected p d w n u a s))(E:derives G (pass(p 6)(p 7)n u a u' a')):derives G (output p (Succ d) w n u' a').
Proof. assert (T:derives G (Le (Succ(s 7))(Succ d))) by (apply ArithmeticSuccessorDeductions.successor_monotone;get S);eapply (packet G p (Succ d) w n u' a' s (Succ(s 7))(s 8));[intros i L;apply B;cbn;lia|get S|apply ArithmeticOccurrenceWordSuffix.pass;get S|exact T|eapply (ArithmeticOccurrenceRouteLive.sweep _ _ _ (p 13));[get M|eapply transitive;[exact T|exact H]|get S|exact E]]. Defined.
Definition copied G p d w n u a s k x e u' a' (M:derives G (seed p))(H:derives G (Le(Succ d)(p 13)))(B:forall i,i<ar true->derives G (Le(s i)(p 0)))(S:derives G (selected p d w (Succ n) u a s))(E:derives G (move(box p) k x e u a u' a')):derives G (output p (Succ d)(append(width(p 12))d w k x e)n u' a').
Proof. assert (T:derives G (Le (Succ(s 7))(Succ d))) by (apply ArithmeticSuccessorDeductions.successor_monotone;get S);eapply (packet G p (Succ d) _ n u' a' s (Succ(s 7))(append(width(p 12))(s 7)(s 8) k x e));[intros i L;apply B;cbn;lia|get S|apply ArithmeticOccurrenceWordSuffix.copy;get S|exact T|eapply (ArithmeticOccurrenceRouteLive.copy _ _ _ (p 13));[get M|eapply transitive;[exact T|exact H]|get S|exact E]]. Defined.
End ArithmeticVariableRouteBounds.
Print Assumptions ArithmeticVariableRouteBounds.copied.
