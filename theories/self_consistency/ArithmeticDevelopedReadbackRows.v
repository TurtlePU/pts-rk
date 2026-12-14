(** Apply the smaller-script induction under fresh binders and carry actual
    source and residual equalities through its bounded output. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFactTransport ArithmeticNormalizedFacts
 ArithmeticCheckerFacts ArithmeticFusedSymbolicHeadStore ArithmeticSuperdevelopmentBinder ArithmeticWorkerBodyParallelProgram
 ArithmeticDevelopedReadback ArithmeticDevelopedReadbackInduction ArithmeticClauseRenaming ArithmeticInductionSyntax
 ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticFusedZeroFrameProvider ArithmeticDomainSyntax
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticReadbackFunctionSyntax ArithmeticNormalizedProgram.
Module ArithmeticDevelopedReadbackRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDevelopedReadback.ArithmeticDevelopedReadback.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition row G p b n t d u:=forall J f y,mv G J f->derives J (edge (ren f p)(rn f n)(rn f t)y)->
 derives J (result (ren f p)b(rn f n)y(rn f d)(rn f u)).
Definition smaller G p b n t c u d (ih:derives G (ArithmeticDevelopedReadbackInduction.previous p d))
 (lt:derives G (Le (Succ c)d))(read:derives G (input p b n t c u)):row G p b n t c u.
Proof.
 intros J f y m e;pose proof (m _ ih) as i;rewrite ArithmeticDevelopedReadbackInduction.prev_ren in i.
 pose proof (m _ read) as r;rewrite input_ren in r;exact (ArithmeticDevelopedReadbackInduction.recurse _ _ _ _ _ _ _ _ _ i (m _ lt) r e).
Defined.
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Definition different G p b n y d u N Y D U
 (en:derives G (Eq n N))(ey:derives G(Eq y Y))(ed:derives G(Eq d D))(eu:derives G(Eq u U))
 (r:derives G(result p b n y d u)):derives G(result p b N Y D U).
Proof.
 eapply open_result;[exact r|];intros J f c m fee old;rewrite result_ren.
 eapply (pack J (ren f p)b _ _ _ _ c);[eapply right_equality;[exact(m _ ed)|exact fee]|].
 pose proof (m _ en);pose proof (m _ ey);pose proof (m _ eu).
 unfold output,ArithmeticNormalizedFacts.fact in *;eapply ArithmeticFactTransport.transport;[|exact old];eqs.
Defined.
Definition start G p b n t d u N T D U y
 (en:derives G (Eq n N))(et:derives G(Eq t T))(ed:derives G(Eq d D))(eu:derives G(Eq u U))
 (got:row G p b n t d u)(e:derives G (ArithmeticFusedSymbolicHeadStore.step p N T y)):
 derives G (result p b N y D U).
Proof.
 pose (id:=fun i:nat=>i).
 assert (m:mv G G id) by (intros a r;rewrite ArithmeticInductionSyntax.rename_identity;exact r).
 pose proof (got G id y m) as a;unfold id in a.
 rewrite !ArithmeticClauseRenaming.term_identity in a.
 eapply (different _ _ _ n y d u _ _ _ _ en (eq_reflexivity _ _) ed eu).
 unfold result,output,edge,ArithmeticSuperdevelopmentBinder.observed,ren in a|-*.
 repeat rewrite ArithmeticClauseRenaming.term_identity in a;apply a,or_right.
 eapply ArithmeticFactTransport.transport;[|exact e];repeat first [split|apply eq_reflexivity|apply symmetry;assumption|exact tt].
Defined.
Definition moved_row G p b n t d u J f (m:mv G J f)(r:row G p b n t d u):
 row J (ren f p)b(rn f n)(rn f t)(rn f d)(rn f u).
Proof.
 intros K g y mg e;pose (h:=fun j=>g(f j)).
 unfold edge,ren in e;rewrite !rename_term_comp in e.
 pose proof (r K h y (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m mg) e) as x.
 unfold result,output,ren,h in x|-*;repeat rewrite rename_term_comp in x;repeat rewrite rename_term_comp;exact x.
Defined.
Definition observed G p b n t d u y (r:row G p b n t d u)(e:derives G(edge p n t y)):
 derives G(result p b n y d u).
Proof.
 pose (id:=fun i:nat=>i);assert (m:mv G G id) by (intros T h;rewrite ArithmeticInductionSyntax.rename_identity;exact h).
 pose proof (r G id y m) as k;unfold id in k;rewrite !ArithmeticClauseRenaming.term_identity in k.
 unfold result,output,edge,ArithmeticSuperdevelopmentBinder.observed,ren in k|-*;rewrite !ArithmeticClauseRenaming.term_identity in k;exact (k e).
Defined.
Definition changed G p b n t d u y (read:derives G(input p b n t d u))(M:models G p)
 (eq:derives G (Eq t y)):derives G (result p b n y d u).
Proof. exact (different _ _ _ n t d u _ _ _ _ (eq_reflexivity _ _)eq(eq_reflexivity _ _)(eq_reflexivity _ _) (unchanged _ _ _ _ _ _ _ M read)). Defined.
Definition input_fields G p b n t d u N T D U
 (en:derives G (Eq n N))(et:derives G(Eq t T))(ed:derives G(Eq d D))(eu:derives G(Eq u U))
 (r:derives G (input p b N T D U)):derives G(input p b n t d u).
Proof. unfold input,ArithmeticNormalizedFacts.fact in *;eapply ArithmeticFactTransport.transport;[|exact r];
 repeat first [split|apply eq_reflexivity|apply symmetry;assumption|exact tt]. Defined.
Definition charge G p b n t d u y c (M:models G p)(read:derives G(input p b n t d u))
 (e:derives G(edge p n t y))(fee:derives G(Le c d)):
 derives G(Le (ArithmeticNormalizedProgram.query (ArithmeticReadbackFunctionSyntax.op b) [n;y;c;u]) (p 12)).
Proof.
 eapply room;[exact M| |exact (ArithmeticDevelopedReadbackInduction.size _ _ _ _ _ _ _ _ read e)| |].
 all:
 unfold bound; eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 - exact (ArithmeticDevelopedReadbackInduction.field _ _ _ _ _ _ _ 0 read).
 - eapply transitive;[exact fee|exact (ArithmeticDevelopedReadbackInduction.field _ _ _ _ _ _ _ 2 read)].
 - exact (ArithmeticDevelopedReadbackInduction.field _ _ _ _ _ _ _ 3 read).
Defined.
End ArithmeticDevelopedReadbackRows.
Print Assumptions ArithmeticDevelopedReadbackRows.smaller.
