(** Allocate the actual first contractum with preselected typed argument and body stamps, preserving their identity in the result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticInitialApplicationCopy ArithmeticOriginalApplicationOccurrences ArithmeticOriginalApplicationBody ArithmeticTypedContractumStamps ArithmeticTypedUniformContractum ArithmeticTypedGuardedContractum ArithmeticUniformContractumRows ArithmeticUniformContractumSupply ArithmeticUniformStampObservers ArithmeticUniformStampSupply ArithmeticUniformSweepActions ArithmeticRankedLabelInitialization ArithmeticRankedLabelCeiling ArithmeticRankedRedexProgram ArithmeticStampCopyProgram ArithmeticStampCopySupply ArithmeticGuardedContractumAmbient ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampPrefixSupply ArithmeticSelectedStampSynthesis ArithmeticSelectedDeclarationHead ArithmeticTypingShiftSetup ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFirstApplicationFixedSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation data:=ArithmeticOriginalApplicationBody.data.
Local Abbreviation label:=ArithmeticOriginalApplicationBody.labelled.
Local Abbreviation box:=ArithmeticOccurrenceCopyCarrier.fields.
Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation slots:=ArithmeticTypedContractumStamps.slots.
Local Abbreviation cap:=ArithmeticStampCopySupply.copy_cap.
Local Abbreviation win:=ArithmeticTypedContractumStamps.window.
Local Abbreviation target:=ArithmeticTypedUniformContractum.target.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation inp S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)).
Local Abbreviation space X:=(ArithmeticSelectedStampPrefixSupply.space (prefixes X)(obs X)).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in get q].
Local Abbreviation first:=ArithmeticInitialApplicationCopy.first.
Local Abbreviation source:=ArithmeticInitialApplicationCopy.source.
Local Abbreviation mark_ren:=ArithmeticInitialApplicationCopy.mark_ren.
Local Abbreviation source_ren:=ArithmeticInitialApplicationCopy.source_ren.
Definition continuation G X p s f x r l h Z:=forall K g V C a v,ext G K g->derives K (first (ren g X)(rs g p)(rs g s)(rn g f)(rn g x) (rs g r)(rn g l)(rn g h) V C a v)->derives K (rename_formula g Z).
Definition lift G X p s f x r l h Z K g (m:ext G K g)(go:continuation G X p s f x r l h Z):continuation K (ren g X)(rs g p)(rs g s)(rn g f)(rn g x)(rs g r)(rn g l)(rn g h)(rename_formula g Z).
Proof.
 intros J z V C a v move O;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (go J _ V C a v (ArithmeticRankedOccurrenceInduction.compose G K J g z m move)).
 unfold first,source,data,label,ArithmeticOriginalApplicationOccurrences.origin in O|-*.
 rewrite (ArithmeticUniformSweepActions.row_ext (rs z (rs g p)) (rs (fun i=>z(g i)) p)) in O by (intros;apply rename_term_comp).
 unfold rs in O|-*;cbn beta in O|-*;rewrite ren_comp,!rename_term_comp in O;exact O.
Defined.
Local Ltac moved m H L:=let t:=fresh in pose proof (m _ H) as t;rewrite L in t;exact t.
Definition closed G X S1 p s f x r l h Z T (M:derives G (ready X))(I:derives G (inp S1 X))(P:derives G (space X))(D:derives G (win (obs X) s))(W:derives G (target (obs X) p s))
 (S:derives G (source X s f x r l h))(MC:derives G (ArithmeticRankedLabelCeiling.model (ArithmeticRankedLabelInitialization.cap(p 0)) T))(go:continuation G X p s f x r l h Z):derives G Z.
Proof.
 pose (b:=mark (r 5)(r 10)(r 12)).
 eapply (ArithmeticTypedUniformContractum.selected G X S1 p s l h b Zero T Z M I P D W MC);[get S|get S|].
 intros K g C a v mv cert fixed.
 set (V:=cap (rs g (slots X (p 1)(p 3) s l h b Zero))).
 apply (go K g V C a v mv).
 pose proof (mv _ S) as S0;rewrite source_ren in S0;pose proof (mv _ D) as dd;rewrite ArithmeticTypedContractumStamps.window_ren in dd.
 apply and_intro;[exact S0|apply and_intro;[apply and_intro;[get dd|exact (and_left _ _ _ cert)]|apply and_intro;[apply and_intro;[get dd|]|exact (and_left _ _ _ fixed)]]].
 pose proof (and_left _ _ _ (and_right _ _ _ cert)) as copied.
 change (derives K (ArithmeticStampCopyProgram.copied C V (rn g l) Zero (rn g(s 6))(rn g b) a)) in copied;unfold b in copied;rewrite mark_ren in copied;exact copied.
Defined.
Definition with_source G X S1 p s f x r l h Z (M:derives G (ready X))(I:derives G (inp S1 X))(P:derives G (space X))(D:derives G (win (obs X) s))(W:derives G (target (obs X) p s))
 (S:derives G (source X s f x r l h))(go:continuation G X p s f x r l h Z):derives G Z.
Proof.
 eapply (ArithmeticUniformStampSupply.ceiling G (ArithmeticRankedLabelInitialization.cap(p 0)));intros K g T m mc.
 eapply (closed K (ren g X)(ArithmeticTypingShiftSetup.rename_parameters g S1)(rs g p)(rs g s)(rn g f)(rn g x)(rs g r)(rn g l)(rn g h) _ T).
 - moved m M ArithmeticSelectedStampLeaves.ready_ren.
 - moved m I ArithmeticSelectedDeclarationHead.inputs_ren.
 - moved m P ArithmeticSelectedStampPrefixSupply.space_ren.
 - moved m D ArithmeticTypedContractumStamps.window_ren.
 - moved m W ArithmeticTypedUniformContractum.target_ren.
 - moved m S source_ren.
 - exact mc.
 - exact (lift G X p s f x r l h Z K g m go).
Defined.
End ArithmeticFirstApplicationFixedSource.
Print Assumptions ArithmeticFirstApplicationFixedSource.with_source.
