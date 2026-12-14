(** Active constructor descent at the supplied beta frame. Both the
    lexical cutoff and the physical shifted replacement are recovered
    under each binder before activating its body. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticSelectedStampViews ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticRankedCompactRows
 ArithmeticOffsetSubstitutionSetup ArithmeticSelectedStampProgram ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource ArithmeticOccurrenceCopyDescent
 ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyActive ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyBinderParts ArithmeticFusedOccurrenceCopyActiveBinder ArithmeticFusedOccurrenceCopyActiveNodes
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyActiveChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term). Local Abbreviation rg:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation row:=ArithmeticUniformStampObservers.row. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation active:=ArithmeticFusedOccurrenceCopyActive.active.
Local Abbreviation args:=ArithmeticFusedOccurrenceCopyOperand.extras. Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings.
Local Abbreviation slots:=ArithmeticFusedOccurrenceCopyActiveSite.slots. Local Abbreviation sb:=ArithmeticFusedOccurrenceCopyActiveBinder.offset_ren.
Local Abbreviation od:=ArithmeticFusedOccurrenceCopyOperand.motive. Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation tag:=ArithmeticSelectedStampViews.btag.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Definition copied Q p cb P (s r:fs) n t l:=active Q od 10(settings 6 p cb(args P(s 1)(r 6)(r 7)(s 7)))n t l.
Lemma fields_ren (p cb s r:fs) P f i:
 ren f(settings 6 p cb(args P(s 1)(r 6)(r 7)(s 7)))i=settings 6(ren f p)(ren f cb)(args(rg f P)((ren f s)1)((ren f r)6)((ren f r)7)((ren f s)7))i.
Proof.
 unfold settings;rewrite ArithmeticFusedOccurrenceCopyInduction.pack_ren;destruct i as [|[|[|[|j]]]];try reflexivity.
 unfold ArithmeticFusedOccurrenceCopyInduction.pack;destruct (j <? 4+6) eqn:B;[|reflexivity];apply Nat.ltb_lt in B.
 do 10 (destruct j as [|j];[reflexivity|]);lia.
Qed.
Lemma copied_ren Q p cb P s r n t l f:rename_formula f(copied Q p cb P s r n t l)=copied Q(ren f p)(ren f cb)(rg f P)(ren f s)(ren f r)(rn f n)(rn f t)(rn f l).
Proof. unfold copied;rewrite ArithmeticFusedOccurrenceCopyActive.active_ren;apply ArithmeticFusedOccurrenceCopyActive.active_ext;apply fields_ren. Qed.
Local Definition select(p:fs)n k t l g:=ArithmeticSelectedStampProgram.selected(p 9)(ArithmeticUniformStampObservers.guard_size p)n k t l g.
Theorem binder G Q p v s r P cb d n k y l g bit A t cv dom al bl B z CV DOM cl zl c ga ha gt ht e BG BH
 (F:frame G p v s d r P)(M:derives G(cm cb))(on:derives G(action(settings 6 p cb(args P(s 1)(r 6)(r 7)(s 7)))k n y l g Zero))
 (tree:derives G(good Q p(Succ n)(binary(tag bit)A t)(bind cv dom al bl)))
 (left:derives G(row p c(Succ n)A al ga ha))(right:derives G(row p c(Succ(Succ n))t bl gt ht))
 (new:derives G(ent(pars p)e(Succ n)z zl BG BH))
 (sel0:derives G(select p(Succ n)k(binary(tag bit)A t)(bind cv dom al bl)g))
 (C:derives G(moves cb k y l(binary(tag bit)A t)(bind cv dom al bl)(binary(tag bit)B z)(bind CV DOM cl zl))):
 derives G(And(copied Q p cb P s r n B cl)(copied Q p cb P s r(Succ n)z zl)).
Proof.
 eapply (ArithmeticFusedOccurrenceCopyBinderParts.children G cb k y l A t al bl cv dom bit B z CV DOM cl zl _ M C);intros K f raised mv images.
 cbn [rename_formula];rewrite !copied_ren;pose (pf:=ren f p);pose(cbf:=ren f cb);pose(sf:=ren f s);pose(rf:=ren f r);pose(Pf:=rg f P).
 pose (ff:=ArithmeticUniformSweepBeta.lift G p v s d r P K f mv F);pose proof(mv _ M) as mc;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mc.
 pose proof(mv _ on) as aa;rewrite sb in aa;pose proof(mv _ tree) as tr;rewrite ArithmeticFusedOccurrenceCopyTreeLive.good_ren,ArithmeticBinaryConstructors.binary_rename in tr;unfold bind in tr;rewrite !ArithmeticCallSyntax.pair_rename in tr.
 pose proof(mv _ left) as L0;pose proof(mv _ right) as R0;rewrite ArithmeticUniformStampObservers.row_ren in L0,R0.
 pose proof(mv _ sel0) as ss;unfold select in ss;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren,ArithmeticBinaryConstructors.binary_rename in ss;unfold bind in ss;rewrite !ArithmeticCallSyntax.pair_rename in ss.
 pose proof(mv _ (ArithmeticRankedCompactRows.field G(pars p)e(Succ n)z zl BG BH 1 new)) as room;change (derives K(Le(Succ(rn f n))(rn f(ArithmeticUniformStampObservers.rank_size p)))) in room;rewrite ArithmeticUniformStampObservers.rank_ren in room.
 eapply (ArithmeticFusedOccurrenceCopyActiveNodes.binder K Q od 6 pf cbf(args Pf(sf 1)(rf 6)(rf 7)(sf 7))(rn f c)(rn f n)(rn f k)(rn f y)(rn f l)(rn f g)(rn f A)(rn f t)(rn f cv)(rn f dom)(rn f al)(rn f bl)(rn f ga)(rn f ha)(rn f gt)(rn f ht)bit(rn f B)(rn f z)(rn f cl)(rn f zl)raised);
 [eapply ArithmeticUniformSweepBetaSource.observers;exact ff|exact tr|exact L0|exact R0|exact aa| |exact ss|exact images].
 intro shift;eapply ArithmeticFusedOccurrenceCopyActiveBinder.witnessed;[exact ff|exact mc|exact room|exact aa|exact shift].
Qed.
End ArithmeticFusedOccurrenceCopyActiveChildren.
Print Assumptions ArithmeticFusedOccurrenceCopyActiveChildren.binder.
