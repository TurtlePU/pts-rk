(** Fold a bounded certificate over exactly the applications of a signed
    source operator. Each method sees both actual copied children; the
    innermost method also sees the original variable lookup and its copy
    dichotomy. The intermediate types and labels may vary at every step. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepInduction
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticFusedSelectedApplication ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedSpineSyntax
 ArithmeticFusedSelectedSpineTotal ArithmeticFusedSelectedSpineStart ArithmeticFusedSelectedSpineLeaf ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceApplicationImages
 ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticFusedOccurrenceCopySpineFoldSyntax
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineFold.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation goal:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.goal. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation prior:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.prior. Local Abbreviation app_head:=ArithmeticFusedSelectedSpineSyntax.app_head.
Local Abbreviation signed:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation table:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation decl:=ArithmeticFusedOccurrenceCopySpineDeclaration.decl. Local Abbreviation outcome:=ArithmeticFusedOccurrenceCopySpineTerminal.outcome.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Definition node G X(e:fs)f x T o uf ux bl br:=ArithmeticFusedOccurrenceCopySpineFrame.frame G X(e 0)(e 1)(e 2)(box e)(e 3)(e 4)(e 5)f x T o uf ux bl br.
Definition result A e f x T o uf ux bl br:=goal A e(app f x)T(label o)(app uf ux)(tag(o 5)bl br).
Definition endcase X(e:fs) f o uf bl:=outcome X(e 1)(e 2)(box e)(e 3)(e 4)(e 5)f(o 10)(pi(o 0)(o 1))uf bl.
Record methods G A X(e:fs):=Methods{
 terminal:forall J g z Y,ext G J g->(forall i,z i=rn g(e i))->Y=ren g X->forall f x T o uf ux bl br,node J Y z f x T o uf ux bl br->
 derives J(decl Y(z 1)(z 2)f(pi(o 0)(o 1)))->derives J(endcase Y z f o uf bl)->derives J(result A z f x T o uf ux bl br);
 extend:forall J g z Y,ext G J g->(forall i,z i=rn g(e i))->Y=ren g X->forall f x T o uf ux bl br,node J Y z f x T o uf ux bl br->
 derives J(app_head f)->derives J(goal A z f(pi(o 0)(o 1))(o 10)uf bl)->derives J(result A z f x T o uf ux bl br)
}.
Definition weaken G H X e f x T o uf ux bl br(F:node G X e f x T o uf ux bl br):node(H::G)X e f x T o uf ux bl br.
Proof. destruct F;constructor;apply under;assumption. Defined.
Definition priced G A X e(ops:methods G A X e)J g z Y(mv:ext G J g)(Z:forall i,z i=rn g(e i))(Y0:Y=ren g X)t f x T o uf ux bl br
 (F:node J Y z f x T o uf ux bl br)(M:derives J(ready Y))(C:derives J(cm(box z)))(P:derives J(prior A Y z t))(Lt:derives J(Le(Succ f)t)):
 derives J(result A z f x T o uf ux bl br).
Proof.
 destruct F as [src fn arg left right parent copied];pose(F:=ArithmeticFusedOccurrenceCopySpineFrame.Frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src fn arg left right parent copied).
 eapply or_elim;[exact(ArithmeticFusedSelectedSpineLeaf.leaf_or_app J Y(z 1)(z 2)f x T o M src)| |].
 - match goal with |-derives (?H::_) _=>pose(more:=fun B(v:derives G B)=>under J H _ (mv _ v));pose(frame:=weaken J H Y z f x T o uf ux bl br F)end.
   eapply(terminal G A X e ops _ g z Y more Z Y0 _ _ _ _ _ _ _ _ frame);[apply here|].
   eapply ArithmeticFusedOccurrenceCopySpineTerminal.at_leaf;[apply under;exact M|apply under;exact C|apply under;exact left|apply here].
 - match goal with |-derives (?H::_) _=>pose(more:=fun B(v:derives G B)=>under J H _ (mv _ v));pose(frame:=weaken J H Y z f x T o uf ux bl br F)end.
   eapply(extend G A X e ops _ g z Y more Z Y0 _ _ _ _ _ _ _ _ frame);[apply here|].
   eapply ArithmeticFusedOccurrenceCopySpineFoldSyntax.old;[apply under;exact P|apply under;exact Lt|apply and_intro;[apply here|apply and_intro;apply under;assumption]].
Defined.
Lemma cm_ext e z(E:forall i,e i=z i):cm(box e)=cm(box z).
Proof. unfold cm,box;repeat rewrite E;reflexivity. Qed.
Theorem through G A X e t T l u a(R:derives G(ready X))(S:derives G(table X(e 0)))(C:derives G(cm(box e)))(ops:methods G A X e)
 (H:derives G(app_head t))(D:derives G(signed X(e 0)(e 1)(e 2)t T l))(Copy:derives G(cp(box e)(e 3)(e 4)(e 5)t l u a)):derives G(goal A e t T l u a).
Proof.
 eapply(ArithmeticFusedOccurrenceCopySpineFoldSyntax.run G A X e t T l u a);[|apply and_intro;[exact H|apply and_intro;[exact D|exact Copy]]].
 intros K g mv z ez t0 T0 l0 u0 a0 ih I.
 pose proof(mv _ R)as ok;rewrite ArithmeticSelectedStampLeaves.ready_ren in ok.
 pose proof(mv _ S)as chart;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren,<-(ez 0) in chart.
 pose proof(mv _ C)as machine;rewrite ArithmeticOccurrenceCopyDescent.models_ren in machine;
 change(derives K(cm(box(rr g e))))in machine;assert(mc:derives K(cm(box z)))by(rewrite(cm_ext z(rr g e)ez);exact machine).
 eapply(ArithmeticFusedSelectedSpineTotal.open_app K t0 _ (and_left _ _ _ I));intros J h f x more eq0.
 unfold goal;rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 pose(e1:=rr h z);pose(X1:=ren h(ren g X)).
 pose proof(more _ chart)as s1;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in s1.
 pose proof(more _ mc)as c1;rewrite ArithmeticOccurrenceCopyDescent.models_ren in c1.
 pose proof(more _ (and_left _ _ _ (and_right _ _ _ I)))as d1;rewrite ArithmeticFusedSelectedTypedMark.row_ren in d1.
 pose proof(more _ (and_right _ _ _ (and_right _ _ _ I)))as m1;rewrite ArithmeticOccurrenceCopyDescent.move_ren in m1.
 assert(d2:derives J(signed X1(e1 0)(e1 1)(e1 2)(app f x)(rn h T0)(rn h l0)))by(eapply ArithmeticFactTransport.transport;[|exact d1];repeat first[split|apply eq_reflexivity|exact eq0|exact tt]).
 pose(c2:=ArithmeticOccurrenceApplicationImages.transport J(box e1)(e1 3)(e1 4)(e1 5)(rn h t0)(rn h l0)(rn h u0)(rn h a0)(app f x)(rn h u0)(rn h a0)eq0(eq_reflexivity J _)(eq_reflexivity J _)m1).
 eapply(ArithmeticFusedOccurrenceCopySpineFrame.read J X1(e1 0)(e1 1)(e1 2)(box e1)(e1 3)(e1 4)(e1 5)f x(rn h T0)(rn h l0)(rn h u0)(rn h a0));[exact s1|exact c1|exact d2|exact c2|].
 intros L j o uf ux bl br last eq_l eq_u eq_a frame;rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 pose(e2:=rr j e1);pose(X2:=ren j X1);pose(comp:=fun i=>j(h(g i))).
 pose(more0:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ mv more);pose(all0:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ more0 last).
 assert(ze:forall i,e2 i=rn comp(e i))by(intro i;unfold e2,e1,rr,comp;rewrite ez,!rename_term_comp;reflexivity).
 assert(xe:X2=ren comp X)by(unfold X2,X1,comp;rewrite !ren_comp;reflexivity).
 pose proof(last _ eq0)as eqf;cbn [rename_formula]in eqf;rewrite ArithmeticBinaryConstructors.binary_rename in eqf.
 pose(sm:=right_equality L _ _ _ (symmetry _ _ _ eqf)(ArithmeticBinaryConstructors.first_bound L TApp(rn j f)(rn j x))).
 pose proof(more _ ok)as ok1;rewrite ArithmeticSelectedStampLeaves.ready_ren in ok1;pose proof(last _ ok1)as ok2;rewrite ArithmeticSelectedStampLeaves.ready_ren in ok2.
 pose proof(last _ c1)as cm2;rewrite ArithmeticOccurrenceCopyDescent.models_ren in cm2.
 pose proof(more _ ih)as ih1;rewrite ArithmeticFusedOccurrenceCopySpineFoldSyntax.prior_ren in ih1;pose proof(last _ ih1)as ih2;rewrite ArithmeticFusedOccurrenceCopySpineFoldSyntax.prior_ren in ih2.
 pose(ans:=priced G A X e ops L comp e2 X2 all0 ze xe _ _ _ _ _ _ _ _ _ frame ok2 cm2 ih2 sm).
 eapply ArithmeticUniformSweepInduction.move;[apply eq_reflexivity|apply symmetry;exact eqf|apply eq_reflexivity|apply symmetry;exact eq_l|apply symmetry;exact eq_u|apply symmetry;exact eq_a|exact ans].
Qed.
End ArithmeticFusedOccurrenceCopySpineFold.
Print Assumptions ArithmeticFusedOccurrenceCopySpineFold.through.
