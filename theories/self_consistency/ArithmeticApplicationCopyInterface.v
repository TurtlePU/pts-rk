(** The caller's two grades survive copying an application into a new
    environment. Its function can acquire a lambda head in the copy. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticFactTransport ArithmeticTreeDeductions
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionSyntax
 ArithmeticRankedOccurrenceInduction ArithmeticRankedGradeFunctionality ArithmeticStampCopyInspection ArithmeticStampCopyStorage ArithmeticStampCopyCases
 ArithmeticStampCopyProgram ArithmeticStampCopyViews ArithmeticStampCopyNodes ArithmeticStampCopyResult ArithmeticStructuralCopyChildren ArithmeticCopiedGradeRecovery
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticApplicationCopyInterface.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation app:=(binary TApp).
Local Abbreviation cp:=ArithmeticStampCopyProgram.copied.
Local Abbreviation cm:=ArithmeticStampCopyProgram.model.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation tables:=ArithmeticStampCopyStorage.tables.
Local Abbreviation rq:=ArithmeticRankedSubstitutionRequest.request.
Local Abbreviation state:=ArithmeticRankedSubstitutionRequest.node.
Local Abbreviation setup:=ArithmeticRankedSubstitutionFrame.setup.
Definition interface q d n y l j i f a h:=And (Eq l (app_stamp j f a))(entry q d n y a i h).
Lemma interface_ren q d n y l j i f a h z:rename_formula z (interface q d n y l j i f a h)=interface (ren z q)(rn z d)(rn z n)(rn z y)(rn z l)(rn z j)(rn z i)(rn z f)(rn z a)(rn z h).
Proof. unfold interface,entry,app_stamp;cbn [rename_formula];rewrite !ArithmeticCallSyntax.pair_rename,fact_rename;reflexivity. Qed.
Definition at_node G p q old s k j m x F y V C W R l d v i f a h
 (P:derives G (model_at p))(T:tables G p)(S:rq G p (Application old) s k j m x (app F y))
 (Q:derives G (model_at q))(CM:derives G (cm V R (Succ W) C))(RM:derives G (raw W R (Succ W)))
 (A:derives G (cp C V (p 11) k (source (Application old) s)(stamp (Application old) s) l))
 (H:derives G (interface q d m y l v i f a h)):derives G (And (Eq (s 7) i)(Eq (s 10) v)).
Proof.
 pose (r:=setup (state S));pose proof (ArithmeticStructuralCopyChildren.both G p false old s k j m x F y P T S) as children.
 pose proof (and_right _ _ _ children) as child;pose proof (ArithmeticRankedSubstitutionFrame.premises (state S)) as orig;destruct orig as [orig1 orig2].
 pose proof (ArithmeticRankedSubstitutionFrame.target_model r) as target;pose proof (ArithmeticRankedSubstitutionFrame.operation_model r) as raw0;pose proof (ArithmeticStampCopyStorage.graph T) as first.
 eapply (ArithmeticStampCopyViews.application G V C W R (p 11) k (s 2)(s 3)(s 4)(s 5)(s 10) l);[exact CM|destruct old;exact A|].
 intros J z l0 r0 mv label left right;pose proof (mv _ H) as hh;rewrite interface_ren in hh.
 pose proof (transitivity _ _ _ _ (symmetry _ _ _ label)(and_left _ _ _ hh)) as pair.
 pose proof (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ pair)) as arg.
 pose (p0:=ren z p);pose (q0:=ren z q).
 assert (Z:derives J (entry q0 (rn z d)(rn z m)(rn z y) r0 (rn z i)(rn z h))).
 { eapply ArithmeticFactTransport.transport;[|eapply and_right;exact hh];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact arg]. }
 cbn [rename_formula];apply and_intro;[|exact (ArithmeticPairDeductions.first _ _ _ _ _ pair)].
 eapply (ArithmeticCopiedGradeRecovery.recover J p0 q0 (rn z V)(rn z C)(rn z W)(rn z R) (rn z(s 0))(rn z(s 1))(rn z(s 3))(rn z(s 5))(rn z(s 7))(rn z(s 8))(rn z k)(rn z m)(rn z y) r0 (rn z d)(rn z m)(rn z i)(rn z h)).
 - exact (ArithmeticRankedOccurrenceInduction.lift_model G p J z mv P).
 - pose proof (mv _ orig2) as h0;unfold ArithmeticRankedRedexCases.right,entry in h0;rewrite fact_rename in h0;destruct old;exact h0.
 - apply and_intro;[pose proof (mv _ first) as h0;unfold ArithmeticStampCopyCases.model_at in h0;rewrite ArithmeticStampCopyProgram.model_rename in h0;exact h0|apply and_intro;[pose proof (mv _ CM) as h0;rewrite ArithmeticStampCopyProgram.model_rename in h0;exact h0|apply and_intro]].
   + pose proof (mv _ raw0) as h0;rewrite ArithmeticCheckerFacts.model_rename in h0;exact h0.
   + pose proof (mv _ RM) as h0;rewrite ArithmeticCheckerFacts.model_rename in h0;exact h0.
 - pose proof (mv _ target) as h0;unfold model_at in h0;rewrite model_rename in h0;exact h0.
 - exact (ArithmeticRankedOccurrenceInduction.lift_model G q J z mv Q).
 - pose proof (mv _ child) as h0;unfold ArithmeticStampCopyNodes.cop_right in h0;rewrite ArithmeticStampCopyResult.output_rename in h0;destruct old;exact h0.
 - exact right.
 - exact Z.
Qed.
End ArithmeticApplicationCopyInterface.
Print Assumptions ArithmeticApplicationCopyInterface.at_node.
