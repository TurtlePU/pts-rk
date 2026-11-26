(** Every local raw and decorated substitution used under a real beta
    is also present in the fixed history's original and copy checkers.
    The registered root and its descendants therefore use the same
    observer coordinates as the decorated pass graph. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStampCopyProgram ArithmeticStampCopySupply ArithmeticRankedCompactRows ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply ArithmeticLiftedCopyBridge ArithmeticLiftedPassStorage
 ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyFixedSite.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term). Local Abbreviation row:=ArithmeticCheckerFacts.fact. Local Abbreviation rm:=ArithmeticCheckerFacts.model.
Local Abbreviation stamp:=ArithmeticStampCopyProgram.copied. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation bound:=ArithmeticLiftedPassStorage.bound. Local Abbreviation cost:=ArithmeticLiftedPassStorage.cost.
Local Abbreviation V:=ArithmeticStampCopySupply.copy_cap. Local Abbreviation wr:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation local:=ArithmeticFusedOccurrenceCopyBetaEdge.tables. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation tables:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges.
Definition fixed(p:fs):=ArithmeticOccurrenceCopyCarrier.fields(p 11)(p 12)(bound p(p 11))(p 13).
Definition switch G R T W U k x t u (E:derives G(Eq R T))(F:derives G(Eq W U))(O:derives G(row R(Succ W)Substitute[k;x;t;u])):
 derives G(row T(Succ U)Substitute[k;x;t;u]).
Proof.
 pose proof(eq_subst G R T(row(Var 0)(Succ(shift_term W))Substitute[shift_term k;shift_term x;shift_term t;shift_term u]))as er;unfold inst in er;rewrite !ArithmeticCheckerFacts.fact_subst in er;cbn [map subst_term]in er;rewrite !instantiate_shift_term in er.
 pose proof(eq_subst G W U(row(shift_term T)(Succ(Var 0))Substitute[shift_term k;shift_term x;shift_term t;shift_term u]))as ew;unfold inst in ew;rewrite !ArithmeticCheckerFacts.fact_subst in ew;cbn [map subst_term]in ew;rewrite !instantiate_shift_term in ew;exact(ew F(er E O)).
Defined.
Definition room G p old s d r P(F:frame G p old s d r P)(eq:derives G(Eq(r 0)(p 11))):derives G(Le(V(wr p s r d))(bound p(p 11))).
Proof.
 pose(arg:=and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ F))).
 pose(l:=ArithmeticRankedCompactRows.field G(pars p)d(s 1)(r 6)(r 7)(s 7)(r 8)3 arg).
 change(derives G(Le(cost(rank p)(p 1)d(r 7)(r 0))(bound p(p 11))));eapply left_equality;
 [apply symmetry;exact(ArithmeticLiftedCopyBridge.cost_end G(rank p)(p 1)d(r 7)(r 0)(p 11) eq)|apply ArithmeticLiftedPassStorage.monotone;[exact(ArithmeticUniformSweepBetaSource.paid _ _ _ _ _ _ _ F)|exact l]].
Defined.
Theorem descend G p q old s d r P C cap flag k y l t a u z
 (R:derives G(ready p q))(D:derives G(edges q old s r))(F:frame G p old s d r P)(A:derives G(cert(wr p s r d)C cap flag))(H:derives G(moves(local p s r d C)k y l t a u z)):
 derives G(moves(fixed p)k y l t a u z).
Proof.
 pose(eq:=ArithmeticLiftedCopyBridge.raw_equations G p q old s r R D);pose(E:=and_right _ _ _ eq);pose(N:=and_left _ _ _ eq).
 apply and_intro.
 - eapply switch;[exact E|exact N|eapply and_left;exact H].
 - eapply(ArithmeticLiftedPassStorage.copy_to G(V(wr p s r d))(bound p(p 11))(p 12)(p 11)C(p 13));
   [exact(room G p old s d r P F N)|eapply ArithmeticLiftedCopyBridge.switch;[exact E|exact N|eapply and_left;exact A]|eapply and_left;do 2 eapply and_right;exact R|eapply and_right;exact H].
Qed.
Theorem root G p q old s d r P C cap flag (R:derives G(ready p q))(D:derives G(edges q old s r))(F:frame G p old s d r P)(A:derives G(cert(wr p s r d)C cap flag)):
 derives G(moves(fixed p)Zero(r 6)(r 7)(r 3)(r 11)(r 9)cap).
Proof. eapply(descend G p q old s d r P C cap flag);[exact R|exact D|exact F|exact A|eapply and_right;exact(ArithmeticFusedOccurrenceCopyBetaEdge.inner G p d old s r P C cap flag F A)]. Qed.
End ArithmeticFusedOccurrenceCopyFixedSite.
Print Assumptions ArithmeticFusedOccurrenceCopyFixedSite.descend.
Print Assumptions ArithmeticFusedOccurrenceCopyFixedSite.root.
