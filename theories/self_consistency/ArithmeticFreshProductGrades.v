(** A call to the freshly bound variable uses exactly the two formation
    grades of its declared product. Compute the adjacent shift and its
    lookup from the declaration before comparing the caller's product. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourceTransfer
 ArithmeticTypedSourceWeakening ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftTransport ArithmeticTypingShiftWitnesses
 ArithmeticTypingShift ArithmeticTypedInsertion ArithmeticSelectedDeclarationHead ArithmeticContextInsertionSyntax ArithmeticRankedLookupInterfaces
 ArithmeticShiftNodeView ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses.
Module ArithmeticFreshProductGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Module S:=ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Local Abbreviation src:=ArithmeticTypedSourceWeakening.source.
Local Abbreviation dst:=ArithmeticTypedSourceWeakening.target.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation name:=(unary TVar).
Local Abbreviation exd:=(binary GExtend).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation ins F:=(ArithmeticContextInsertionSyntax.insertion (S.insert_table F)(Succ (S.context_bound F))).
Local Abbreviation shift F k u v:=(fact (S.shift_table F)(Succ (S.shift_bound F)) Shift [k;u;v]).
Local Abbreviation mods:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation rn:=rename_term.
Local Abbreviation fs:=(nat->term).
Definition ren (f:nat->nat) (p:fs):=fun i=>rn f (p i).
Definition sorted_shift G F n D k E t u a i (M:derives G (S.conditions F)) (I:derives G (ins F n D k E))
 (T:derives G (sorted (src F) n D t a i)) (H:derives G (shift F k t u)):derives G (sorted (dst F) (Succ n) E u a i).
Proof.
 pose proof (and_left _ _ _ T) as ty;pose proof (and_right _ _ _ T) as nv.
 pose proof (ArithmeticTypingShiftWitnesses.classifier _ F n D t a i k M (ArithmeticTypingShiftTransport.cutoff _ F _ _ _ _ M I) ty nv) as cs.
 apply and_intro;[eapply and_right;exact (ArithmeticTypingShift.typing_transport _ F _ _ _ _ _ _ _ _ M ty I H cs)|exact (ArithmeticTypingShiftCarrier.old_fact _ F Natural _ M nv)].
Qed.
Definition components G F n D k E A B U V a i b j (M:derives G (S.conditions F)) (I:derives G (ins F n D k E))
 (T:derives G (grades (src F) n D A B a i b j)) (H:derives G (shift F k A U)) (L:derives G (shift F (Succ k) B V)):
 derives G (grades (dst F) (Succ n) E U V a i b j).
Proof.
 pose proof (and_right _ _ _ T) as right.
 pose proof (ArithmeticTypingShiftCarrier.typed_context _ F _ _ _ _ M (and_left _ _ _ right)) as ctx.
 apply and_intro;[exact (sorted_shift _ F _ _ _ _ _ _ _ _ M I (and_left _ _ _ T) H)|
 exact (sorted_shift _ F _ _ _ _ _ _ _ _ M (ArithmeticTypingShiftTransport.lift_insertion _ F _ _ _ _ _ _ M I ctx H) right L)].
Qed.
Definition decl (p:fs):=pi (p 2)(p 3).
Definition ctx (p:fs):=exd (p 1)(decl p).
Definition use_pi (p:fs):=pi (p 11)(p 12).
Definition premises F Y (p:fs):=And (S.conditions F)(And (mods Y)
 (And (norm (src F)(p 0)(decl p))(And (sorted (src F)(p 0)(p 1)(decl p)(p 4)(p 5))
 (And (grades (src F)(p 0)(p 1)(p 2)(p 3)(p 6)(p 7)(p 8)(p 9))
 (And (typing Y (Succ(p 0))(ctx p)(name(p 10))(use_pi p))(And (number Y (p 10) Zero)
 (grades Y (Succ(p 0))(ctx p)(p 11)(p 12)(p 13)(p 14)(p 15)(p 16)))))))).
Definition agree (p:fs):=And (Eq (p 14)(p 7))(Eq (p 16)(p 9)).
Lemma premises_ren F Y p f:rename_formula f (premises F Y p)=premises (S.rename_parameters f F)(ArithmeticHereditaryNormalSetup.rename_parameters f Y)(ren f p).
Proof. unfold premises,ctx,decl,use_pi;cbn [rename_formula];rewrite S.conditions_rename,ArithmeticTypedSourceTransfer.models_rename,ArithmeticHereditaryNormalSyntax.normal_rename,sorted_rename,!ArithmeticRankedLookupInterfaces.grades_ren,typing_rename,number_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition at_parts G F Y p z U V (P:derives G (premises F Y p)) (H:derives G (shift F Zero (decl p) z))
 (E:derives G (Eq z (pi U V))) (A:derives G (shift F Zero (p 2) U)) (B:derives G (shift F (Succ Zero)(p 3) V)):derives G (agree p).
Proof.
 assert (M:derives G (S.conditions F)) by get P.
 assert (sd:derives G (sorted (src F)(p 0)(p 1)(decl p)(p 4)(p 5))) by get P.
 assert (nd:derives G (norm (src F)(p 0)(decl p))) by get P.
 pose proof (ArithmeticSelectedDeclarationHead.lookup _ F _ _ _ _ _ _ M (and_left _ _ _ sd) nd (and_right _ _ _ sd) H) as look.
 pose proof (ArithmeticTypedInsertion.construct _ F _ _ _ _ _ M (and_left _ _ _ sd) nd (and_right _ _ _ sd)) as ext.
 eapply (ArithmeticRankedLookupInterfaces.recover G Y (dst F) (Succ(p 0))(ctx p)(p 10) Zero (p 11)(p 12) U V (p 13)(p 14)(p 15)(p 16)(p 6)(p 7)(p 8)(p 9)).
 - get P.
 - apply and_intro;[exact (S.target_original _ _ M)|exact (S.target_auxiliary _ _ M)].
 - get P.
 - get P.
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;exact look];repeat first [split|exact tt|apply eq_reflexivity|exact E].
 - get P.
 - eapply (components _ F _ _ Zero);[exact M|eapply and_left;exact ext|get P|exact A|exact B].
Qed.
Definition split_shift G F Y p z (P:derives G (premises F Y p)) (H:derives G (shift F Zero (decl p) z)):derives G (agree p).
Proof.
 assert (M:derives G (S.conditions F)) by get P.
 pose proof (ArithmeticShiftNodeView.node_view _ ArithmeticBinaryConstructors.PiNode _ _ Zero (p 2)(p 3) z (S.shift_original _ _ M) H) as parts.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact parts];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?J::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G (S.shift_bound F) J);pose proof (here K J) as row end.
 pose (f:=fun i=>2+i).
 eapply (at_parts _ (S.rename_parameters f F)(ArithmeticHereditaryNormalSetup.rename_parameters f Y)(ren f p)(rn f z)(Var 1)(Var 0)).
 - pose proof (m _ P) as q;rewrite premises_ren in q;exact q.
 - pose proof (m _ H) as q;rewrite fact_rename in q;cbn [map] in q;unfold decl in q;rewrite ArithmeticBinaryConstructors.binary_rename in q;exact q.
 - eapply and_left;exact row.
 - eapply and_left;eapply and_right;exact row.
 - do 2 eapply and_right;exact row.
Qed.
Theorem matches G F Y p (P:derives G (premises F Y p)):derives G (agree p).
Proof.
 assert (M:derives G (S.conditions F)) by get P.
 assert (sd:derives G (sorted (src F)(p 0)(p 1)(decl p)(p 4)(p 5))) by get P.
 eapply ex_elim;[exact (ArithmeticTypingShiftCarrier.subject_shift _ F _ _ _ _ Zero M (zero _ _) (and_left _ _ _ sd))|].
 match goal with |-derives (?J::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G J) end.
 eapply (split_shift _ (S.rename_parameters Datatypes.S F)(ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Y)(ren Datatypes.S p)(Var 0)).
 - pose proof (m _ P) as q;rewrite premises_ren in q;exact q.
 - do 2 eapply and_right;apply here.
Qed.
End ArithmeticFreshProductGrades.
Print Assumptions ArithmeticFreshProductGrades.matches.
