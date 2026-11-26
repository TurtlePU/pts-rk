(** Each application on a copied signed spine has a common source
    typing and a joint operation on both children. Its function and
    argument keep their actual, separately chosen output marks. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction
 ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedTypedMark
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkView ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceApplicationImages ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineFrame.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation label:=ArithmeticFusedSelectedApplication.label. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation table:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Record frame G X Z n D cb k y m f x T o uf ux bl br:=Frame{
 original:derives G(orig X n D f x T o);
 function:derives G(row X Z n D f(pi(o 0)(o 1))(o 10));
 argument:derives G(row X Z n D x(o 0)(o 12));
 left:derives G(cp cb k y m f(o 10)uf bl);
 right:derives G(cp cb k y m x(o 12)ux br);
 source:derives G(row X Z n D(app f x)T(label o));
 copied:derives G(cp cb k y m(app f x)(label o)(app uf ux)(tag(o 5)bl br))
}.
Definition lift G X Z n D cb k y m f x T o uf ux bl br K g(move:ext G K g)(F:frame G X Z n D cb k y m f x T o uf ux bl br):
 frame K(ren g X)(rn g Z)(rn g n)(rn g D)(rr g cb)(rn g k)(rn g y)(rn g m)(rn g f)(rn g x)(rn g T)(rr g o)(rn g uf)(rn g ux)(rn g bl)(rn g br).
Proof. destruct F as [O A B L R S C];constructor.
 - pose proof(move _ O)as h;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in h;exact h.
 - pose proof(move _ A)as h;rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - pose proof(move _ B)as h;rewrite ArithmeticFusedSelectedTypedMark.row_ren in h;exact h.
 - pose proof(move _ L)as h;rewrite ArithmeticOccurrenceCopyDescent.move_ren in h;exact h.
 - pose proof(move _ R)as h;rewrite ArithmeticOccurrenceCopyDescent.move_ren in h;exact h.
 - pose proof(move _ S)as h;rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedSelectedSpineSyntax.label_ren in h;exact h.
 - pose proof(move _ C)as h;rewrite ArithmeticOccurrenceCopyDescent.move_ren,!ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedSelectedSpineSyntax.label_ren in h.
   unfold tag in h|-*;rewrite !ArithmeticCallSyntax.pair_rename in h;exact h.
Defined.
Definition old_label G cb k y m t l u a z(E:derives G(Eq l z))(H:derives G(cp cb k y m t l u a)):derives G(cp cb k y m t z u a).
Proof. apply and_intro;[eapply and_left;exact H|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact H];repeat first[split|apply eq_reflexivity|exact E|exact tt]]. Defined.
Theorem read G X Z n D cb k y m f x T l u a result (S:derives G(table X Z))(M:derives G(cm cb))
 (R:derives G(row X Z n D(app f x)T l))(C:derives G(cp cb k y m(app f x)l u a))
 (go:forall K g o uf ux bl br,ext G K g->derives K(Eq(rn g l)(label o))->derives K(Eq(rn g u)(app uf ux))->derives K(Eq(rn g a)(tag(o 5)bl br))->
 frame K(ren g X)(rn g Z)(rn g n)(rn g D)(rr g cb)(rn g k)(rn g y)(rn g m)(rn g f)(rn g x)(rn g T)o uf ux bl br->derives K(rename_formula g result)):derives G result.
Proof.
 eapply ArithmeticFusedSelectedTypedMarkView.application;[exact S|exact R|];intros J g o step eq orig0 fn arg.
 pose proof(step _ C)as copied;rewrite ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticBinaryConstructors.binary_rename in copied.
 pose proof(step _ M)as tbl;rewrite ArithmeticOccurrenceCopyDescent.models_ren in tbl.
 eapply(ArithmeticOccurrenceApplicationImages.children J(rr g cb)(rn g k)(rn g y)(rn g m)(rn g f)(rn g x)(o 10)(o 12)(o 5)(rn g u)(rn g a));[exact tbl|eapply old_label;[exact eq|exact copied]|].
 intros K z uf ux bl br next tr mr lfn rarg;pose(gg:=fun i=>z(g i));pose(both:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ step next);rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(next _ orig0)as o0;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ren_comp,!rename_term_comp in o0.
 pose proof(next _ fn)as a0;rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename,ren_comp,!rename_term_comp in a0.
 pose proof(next _ arg)as b0;rewrite ArithmeticFusedSelectedTypedMark.row_ren,ren_comp,!rename_term_comp in b0.
 pose proof(next _ eq)as comp;cbn [rename_formula]in comp;rewrite ArithmeticFusedSelectedSpineSyntax.label_ren,rename_term_comp in comp;rewrite rename_term_comp in tr,mr.
 pose proof(both _ R)as parent;rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename in parent.
 pose proof(both _ C)as whole;rewrite ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticBinaryConstructors.binary_rename in whole.
 eapply(go K gg(rr z o)uf ux bl br both comp tr mr);constructor;[exact o0|exact a0|exact b0| | | |].
 - unfold cp,ArithmeticOccurrenceCopyDescent.move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,rr in lfn|-*;repeat rewrite rename_term_comp in lfn;exact lfn.
 - unfold cp,ArithmeticOccurrenceCopyDescent.move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,rr in rarg|-*;repeat rewrite rename_term_comp in rarg;exact rarg.
 - eapply ArithmeticFactTransport.transport;[|exact parent];repeat first[split|apply eq_reflexivity|exact comp|exact tt].
 - eapply ArithmeticOccurrenceApplicationImages.transport;[apply eq_reflexivity|exact tr|exact mr|eapply old_label;[exact comp|exact whole]].
Qed.
End ArithmeticFusedOccurrenceCopySpineFrame.
Print Assumptions ArithmeticFusedOccurrenceCopySpineFrame.read.
