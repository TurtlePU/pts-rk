(** Descend the very same guarded copy through a source application.
    A child inherits its corresponding old stamp and physical image, its
    source-table branch, and its selected-variable guard. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSelectedStampWitness
 ArithmeticSelectedStampStorage ArithmeticSelectedStampLeaves ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticOccurrenceCopyDescent
 ArithmeticOccurrenceApplicationImages ArithmeticOriginalApplicationOccurrences ArithmeticHereditaryNormalSetup ArithmeticRankedRedexProgram
 ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineTable ArithmeticFusedSelectedSpineView ArithmeticFusedSelectedSpineStart
 ArithmeticFusedSelectedQuerySource ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedQueryChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation row:=ArithmeticFusedSelectedSpineSyntax.row.
Local Abbreviation model:=ArithmeticFusedSelectedSpineTable.model. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation select:=ArithmeticSelectedStampStorage.sel. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation copying:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation branch:=ArithmeticFusedSelectedSpineView.branch.
Definition inherited X (w:fs)t T l y b:=And (branch X (w 2)t T l)
 (And(select (obs X)(selections X)(w 0)(w 4)t l(w 7))(copying (box w)(w 4)(w 5)(w 6)t l y b)).
Lemma inherited_ren X w t T l y b f:rename_formula f(inherited X w t T l y b)=
 inherited (ren f X)(act f w)(rn f t)(rn f T)(rn f l)(rn f y)(rn f b).
Proof. unfold inherited,branch,select,Not;cbn [rename_formula];rewrite ArithmeticFusedSelectedSpineSyntax.row_ren,
 ArithmeticFusedSelectedSpineSyntax.app_ren,ArithmeticSelectedStampProgram.selected_rename,ArithmeticOccurrenceCopyDescent.move_ren;reflexivity. Qed.
Definition view G X w fn x T l Y L result (E:derives G(inherited X w (app fn x)T l Y L))(Z:derives G(model X (w 0)(w 1)(w 2)))
 (go:forall J f o,mv G J f->derives J(orig (ren f X)(rn f(w 0))(rn f(w 1))(rn f fn)(rn f x)(rn f T)o)->
 derives J(row (ren f X)(rn f(w 2))(app(rn f fn)(rn f x))(rn f T)(label o))->
 derives J(branch (ren f X)(rn f(w 2))(rn f fn)(pi(o 0)(o 1))(o 10))->derives J(branch (ren f X)(rn f(w 2))(rn f x)(o 0)(o 12))->
 derives J(select (obs(ren f X))(selections(ren f X))(rn f(w 0))(rn f(w 4))(app(rn f fn)(rn f x))(label o)(rn f(w 7)))->
 derives J(copying (box(act f w))(rn f(w 4))(rn f(w 5))(rn f(w 6))(app(rn f fn)(rn f x))(label o)(rn f Y)(rn f L))->
 derives J(rename_formula f result)):derives G result.
Proof.
 assert (at_row:derives G(row X (w 2)(app fn x)T l)).
 { eapply or_elim;[eapply and_left;exact E|apply false_elim;eapply imp_elim;[apply here|apply under,ArithmeticFusedSelectedSpineStart.present]|apply here]. }
 eapply ArithmeticFusedSelectedSpineView.view;[exact Z|exact at_row|];intros J f o m O eq left right.
 pose proof (m _ E) as e;rewrite inherited_ren,ArithmeticBinaryConstructors.binary_rename in e.
 pose proof (m _ at_row) as row0;rewrite ArithmeticFusedSelectedSpineSyntax.row_ren,ArithmeticBinaryConstructors.binary_rename in row0.
 eapply (go J f o m);[exact O| |exact left|exact right| |].
 - eapply ArithmeticFactTransport.transport;[|exact row0];repeat first [split|exact tt|apply eq_reflexivity|exact eq].
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;exact e];repeat first [split|exact tt|apply eq_reflexivity|exact eq].
 - apply and_intro;[do 2 eapply and_right in e;eapply and_left;exact e|eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact e]];
   repeat first [split|exact tt|apply eq_reflexivity|exact eq].
Defined.
Theorem descend G X w fn x o Y L result (M:derives G(ready X))(C:derives G(cm(box w)))
 (left:derives G(branch X (w 2)fn(pi(o 0)(o 1))(o 10)))(right:derives G(branch X (w 2)x(o 0)(o 12)))
 (G0:derives G(select (obs X)(selections X)(w 0)(w 4)(app fn x)(label o)(w 7)))
 (S:derives G(copying (box w)(w 4)(w 5)(w 6)(app fn x)(label o)Y L))
 (go:forall J f y v b c,mv G J f->derives J(Eq (rn f Y)(app y v))->derives J(Eq (rn f L)(stamp (rn f(o 5))b c))->
 derives J(inherited (ren f X)(act f w)(rn f fn)(pi(rn f(o 0))(rn f(o 1)))(rn f(o 10))y b)->
 derives J(inherited (ren f X)(act f w)(rn f x)(rn f(o 0))(rn f(o 12))v c)->
 derives J(rename_formula f result)):derives G result.
Proof.
 pose (model0:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M)))).
 pose (guards:=ArithmeticSelectedStampViews.application G (ArithmeticSelectedStampStorage.size(obs X))(selections X)(syntax_bound(obs X))(syntax_table(obs X))(w 0)(w 4)
  fn x (o 10)(o 12)(o 5)(w 7) model0 G0).
 eapply (ArithmeticOccurrenceApplicationImages.children G (box w)(w 4)(w 5)(w 6)fn x (o 10)(o 12)(o 5)Y L);[exact C|exact S|].
 intros J f y v b c m ey el cy cv.
 pose proof (m _ left) as fr;pose proof (m _ right) as ar;unfold branch,Not in fr,ar;cbn [rename_formula] in fr,ar;
 rewrite ArithmeticFusedSelectedSpineSyntax.app_ren,ArithmeticFusedSelectedSpineSyntax.row_ren in fr,ar;rewrite ArithmeticBinaryConstructors.binary_rename in fr.
 pose proof (m _ guards) as gd;cbn [rename_formula] in gd;rewrite !ArithmeticSelectedStampProgram.selected_rename in gd.
 eapply (go J f y v b c m ey el);apply and_intro;[exact fr|apply and_intro;[eapply and_left;exact gd|exact cy]|exact ar|apply and_intro;[eapply and_right;exact gd|exact cv]].
Qed.
End ArithmeticFusedSelectedQueryChildren.
Print Assumptions ArithmeticFusedSelectedQueryChildren.descend.
