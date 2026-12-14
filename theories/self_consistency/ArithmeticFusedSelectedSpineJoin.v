(** Install a genuine source application with both recursive children on
    their chosen stamps. Its reconstructed source typing is the same rule
    with the same dependent product and the same numerical grades. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness
 ArithmeticRankStampRequest ArithmeticRankStampNodes ArithmeticRankedLookupInterfaces ArithmeticApplicationGradeDecoration ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineTable ArithmeticFusedSelectedSpineRows
 ArithmeticFusedSelectedSpineView ArithmeticFusedSelectedSpineChoice ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedSpineJoin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedSpineSyntax.ArithmeticFusedSelectedSpineSyntax.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation model:=ArithmeticFusedSelectedSpineTable.model. Local Abbreviation branch:=ArithmeticFusedSelectedSpineView.branch.
Local Abbreviation choice:=ArithmeticFusedSelectedSpineChoice.choice. Local Abbreviation available:=ArithmeticFusedSelectedSpineChoice.available.
Local Abbreviation req:=ArithmeticRankStampRequest.request.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in field v].
Definition labels (o:fs) l h r z j:=match j with 10=>l|11=>h|12=>r|13=>z|_=>o j end.
Definition join G X n D Z f x T o l h r z (M:derives G (ready X))(S:derives G (model X n D Z))
 (O:derives G(orig X n D f x T o))(L:derives G(payload X n D f(o 9)l h))(R:derives G(payload X n D x(o 3)r z))
 (left:derives G(branch X Z f(pi(o 0)(o 1)) l))(right:derives G(branch X Z x(o 0)r)):
 derives G(available X Z (app f x)T).
Proof.
 pose (w:=labels o l h r z).
 assert (actual:derives G(orig X n D f x T w)).
 { apply and_intro;[eapply and_left;exact O|apply and_intro;[eapply and_left;eapply and_right;exact O|]].
   eapply (ArithmeticApplicationGradeDecoration.label G X n D f x T (o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(o 9)l h r z);
   [exact M|eapply and_left;exact O|eapply and_left;do 2 eapply and_right;exact O|exact L|exact R]. }
 eapply (ArithmeticFusedSelectedSpineChoice.store G X Z (app f x)T(label w)).
 - pose (whole:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ actual)))).
   exact (ArithmeticRankStampNodes.used G (obs X) _ _ _ _ _ _ 3 (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ whole)))).
 - eapply ArithmeticFusedSelectedSpineRows.install;[exact S|exact actual|exact left|exact right].
Defined.
Lemma branch_ren X Z t T l f:rename_formula f (branch X Z t T l)=branch (ren f X)(rn f Z)(rn f t)(rn f T)(rn f l).
Proof. unfold branch,Not;cbn [rename_formula];rewrite app_ren,row_ren;reflexivity. Qed.
Definition operand G X n D Z f x T o l h (M:derives G (ready X))(S:derives G(model X n D Z))
 (O:derives G (orig X n D f x T o))(L:derives G(payload X n D f(o 9)l h))(left:derives G(branch X Z f(pi(o 0)(o 1))l))
 (R:derives G(choice X Z x(o 0))):derives G(available X Z (app f x)T).
Proof.
 pose (marked:=and_right _ _ _ (and_right _ _ _ O));pose (typed:=and_left _ _ _ O).
 assert (grades:derives G(ArithmeticRankedLookupInterfaces.grades (obs X)n D(o 0)(o 1)(o 2)(o 3)(o 4)(o 5))) by field typed.
 eapply (ArithmeticFusedSelectedSpineChoice.update G X n D Z x (o 0)(o 3)(o 12)(o 13) Zero Zero (o 2) Zero Zero Zero);
 [exact M|exact S|field marked|apply or_right,or_left;field grades|exact R|].
 intros K g r z m rhs right;rewrite ArithmeticFusedSelectedSpineChoice.available_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 pose proof (m _ S) as ss;rewrite ArithmeticFusedSelectedSpineTable.model_ren in ss.
 pose proof (m _ O) as oo;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in oo.
 pose proof (m _ L) as ll;rewrite payload_ren in ll.
 pose proof (m _ left) as lb;rewrite branch_ren,ArithmeticBinaryConstructors.binary_rename in lb.
 eapply (join K (ren g X)(rn g n)(rn g D)(rn g Z)(rn g f)(rn g x)(rn g T)(rs g o)(rn g l)(rn g h)r z);
 [exact mm|exact ss|exact oo|exact ll|exact rhs|exact lb|exact right].
Defined.
Theorem children G X n D Z f x T o (M:derives G (ready X))(S:derives G(model X n D Z))
 (O:derives G (orig X n D f x T o))(L:derives G(choice X Z f(pi(o 0)(o 1))))(R:derives G(choice X Z x(o 0))):
 derives G(available X Z (app f x)T).
Proof.
 pose (marked:=and_right _ _ _ (and_right _ _ _ O));pose (typed:=and_left _ _ _ O).
 assert (grades:derives G(ArithmeticRankedLookupInterfaces.grades (obs X)n D(o 0)(o 1)(o 2)(o 3)(o 4)(o 5))) by field typed.
 eapply (ArithmeticFusedSelectedSpineChoice.update G X n D Z f(pi(o 0)(o 1))(o 9)(o 10)(o 11)(o 0)(o 1)(o 2)(o 3)(o 4)(o 5));
 [exact M|exact S|field marked| |exact L|].
 - apply or_right,or_right,and_intro;[apply eq_reflexivity|apply and_intro;[field grades|apply and_intro;[field grades|field marked]]].
 - intros K g l h m fn left;rewrite ArithmeticFusedSelectedSpineChoice.available_ren,ArithmeticBinaryConstructors.binary_rename.
   pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
   pose proof (m _ S) as ss;rewrite ArithmeticFusedSelectedSpineTable.model_ren in ss.
   pose proof (m _ O) as oo;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in oo.
   pose proof (m _ R) as rr;rewrite ArithmeticFusedSelectedSpineChoice.choice_ren in rr.
   rewrite ArithmeticBinaryConstructors.binary_rename in left.
   eapply (operand K (ren g X)(rn g n)(rn g D)(rn g Z)(rn g f)(rn g x)(rn g T)(rs g o)l h);
   [exact mm|exact ss|exact oo|exact fn|exact left|exact rr].
Qed.
End ArithmeticFusedSelectedSpineJoin.
Print Assumptions ArithmeticFusedSelectedSpineJoin.children.
