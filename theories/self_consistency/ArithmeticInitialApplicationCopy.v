(** The first substitution into an original application chooses both operands'
    source stamps in the very typing used to initialize its actual contractum.
    The copy certificate and the fixed ranked result refer to the same label. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticOriginalApplicationOccurrences ArithmeticOriginalApplicationBody ArithmeticTypedContractumStamps ArithmeticTypedUniformContractum ArithmeticTypedGuardedContractum ArithmeticUniformContractumRows ArithmeticUniformContractumSupply ArithmeticUniformStampObservers ArithmeticUniformStampSupply ArithmeticUniformSweepActions ArithmeticRankedLabelInitialization ArithmeticRankedLabelCeiling ArithmeticRankedRedexProgram ArithmeticStampCopyProgram ArithmeticStampCopySupply ArithmeticGuardedContractumAmbient ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampPrefixSupply ArithmeticSelectedStampSynthesis ArithmeticSelectedDeclarationHead ArithmeticTypingShiftSetup ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticInitialApplicationCopy.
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
Definition source X (s:fs) f x r l h:=And (data X s f x r)(And (Eq (s 6)(app f x))(And (Eq (r 5)(s 9))(And (label X s r)(payload X (s 0)(s 1)(s 5)(s 4) l h)))).
Lemma mark_ren a l r g:rn g(mark a l r)=mark (rn g a)(rn g l)(rn g r).
Proof. unfold mark;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma data_ren X s f x r g:rename_formula g (data X s f x r)=data (ren g X)(rs g s)(rn g f)(rn g x)(rs g r).
Proof. unfold data;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma label_ren X s r g:rename_formula g (label X s r)=label (ren g X)(rs g s)(rs g r).
Proof. unfold label;rewrite payload_ren,ArithmeticBinaryConstructors.binary_rename,mark_ren;reflexivity. Qed.
Lemma source_ren X s f x r l h g:rename_formula g (source X s f x r l h)=source (ren g X)(rs g s)(rn g f)(rn g x)(rs g r)(rn g l)(rn g h).
Proof. unfold source;cbn [rename_formula];rewrite data_ren,label_ren,payload_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition first X (p s:fs) f x r l h V C a v:=let q:=box (s 12)(s 13) V C in And (source X s f x r l h)(And (models q)(And (moves q Zero (s 5) l (s 6)(mark (r 5)(r 10)(r 12))(s 10) a)(row p (s 11)(s 0)(s 10) a (s 9) v))).
Definition continuation G X p s f x Z:=forall K g r l h V C a v,ext G K g->derives K (first (ren g X)(rs g p)(rs g s)(rn g f)(rn g x) r l h V C a v)->derives K (rename_formula g Z).
Definition lift G X p s f x Z K g (m:ext G K g)(go:continuation G X p s f x Z):continuation K (ren g X)(rs g p)(rs g s)(rn g f)(rn g x)(rename_formula g Z).
Proof.
 intros J z r l h V C a v move O;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (go J _ r l h V C a v (ArithmeticRankedOccurrenceInduction.compose G K J g z m move)).
 unfold first,source,data,label in O|-*.
 rewrite (ArithmeticUniformSweepActions.row_ext (rs z (rs g p)) (rs (fun i=>z(g i)) p)) in O by (intros;apply rename_term_comp).
 unfold rs in O|-*;cbn beta in O|-*;rewrite ren_comp,!rename_term_comp in O;exact O.
Defined.
Local Ltac moved m H L:=let t:=fresh in pose proof (m _ H) as t;rewrite L in t;exact t.
Definition closed G X S1 p s f x r l h Z T (M:derives G (ready X))(I:derives G (inp S1 X))(P:derives G (space X))(D:derives G (win (obs X) s))(W:derives G (target (obs X) p s))
 (S:derives G (source X s f x r l h))(MC:derives G (ArithmeticRankedLabelCeiling.model (ArithmeticRankedLabelInitialization.cap(p 0)) T))(go:continuation G X p s f x Z):derives G Z.
Proof.
 pose (b:=mark (r 5)(r 10)(r 12)).
 eapply (ArithmeticTypedUniformContractum.selected G X S1 p s l h b Zero T Z M I P D W MC);[get S|get S|].
 intros K g C a v mv cert fixed.
 set (V:=cap (rs g (slots X (p 1)(p 3) s l h b Zero))).
 apply (go K g (rs g r)(rn g l)(rn g h) V C a v mv).
 pose proof (mv _ S) as S0;rewrite source_ren in S0;pose proof (mv _ D) as dd;rewrite ArithmeticTypedContractumStamps.window_ren in dd.
 apply and_intro;[exact S0|apply and_intro;[apply and_intro;[get dd|exact (and_left _ _ _ cert)]|apply and_intro;[apply and_intro;[get dd|]|exact (and_left _ _ _ fixed)]]].
 pose proof (and_left _ _ _ (and_right _ _ _ cert)) as copied.
 change (derives K (ArithmeticStampCopyProgram.copied C V (rn g l) Zero (rn g(s 6))(rn g b) a)) in copied;unfold b in copied;rewrite mark_ren in copied;exact copied.
Defined.
Definition with_source G X S1 p s f x r l h Z (M:derives G (ready X))(I:derives G (inp S1 X))(P:derives G (space X))(D:derives G (win (obs X) s))(W:derives G (target (obs X) p s))
 (S:derives G (source X s f x r l h))(go:continuation G X p s f x Z):derives G Z.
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
 - exact (lift G X p s f x Z K g m go).
Defined.
Definition with_body G X S1 p s f x r Z (M:derives G (ready X))(I:derives G (inp S1 X))(P:derives G (space X))(D:derives G (win (obs X) s))(W:derives G (target (obs X) p s))(E:derives G (Eq (s 6)(app f x)))(O:derives G (data X s f x r))(J:derives G (Eq (r 5)(s 9)))(L:derives G (label X s r))(go:continuation G X p s f x Z):derives G Z.
Proof.
 eapply (open_output G X (s 0)(s 1)(s 5)(s 4));[eapply (ArithmeticSelectedStampSynthesis.synthesize _ X S1 _ _ _ (s 2)(s 3));[exact M|exact I|get D|get D|get D]|].
 intros K g m l h lx;eapply (with_source K (ren g X)(ArithmeticTypingShiftSetup.rename_parameters g S1)(rs g p)(rs g s)(rn g f)(rn g x)(rs g r) l h).
 - moved m M ArithmeticSelectedStampLeaves.ready_ren.
 - moved m I ArithmeticSelectedDeclarationHead.inputs_ren.
 - moved m P ArithmeticSelectedStampPrefixSupply.space_ren.
 - moved m D ArithmeticTypedContractumStamps.window_ren.
 - moved m W ArithmeticTypedUniformContractum.target_ren.
 - apply and_intro;[moved m O data_ren|apply and_intro;[pose proof (m _ E) as ee;cbn [rename_formula] in ee;rewrite ArithmeticBinaryConstructors.binary_rename in ee;exact ee|apply and_intro;[exact (m _ J)|apply and_intro;[moved m L label_ren|exact lx]]]].
 - exact (lift G X p s f x Z K g m go).
Defined.
Theorem from_window G X S1 p s f x Z (M:derives G (ready X))(I:derives G (inp S1 X))(P:derives G (space X))(D:derives G (win (obs X) s))(W:derives G (target (obs X) p s))(E:derives G (Eq (s 6)(app f x)))(go:continuation G X p s f x Z):derives G Z.
Proof.
 eapply (ArithmeticOriginalApplicationBody.choose G X S1 s f x Z M I D E);intros K g r m O J L.
 eapply (with_body K (ren g X)(ArithmeticTypingShiftSetup.rename_parameters g S1)(rs g p)(rs g s)(rn g f)(rn g x) r).
 - moved m M ArithmeticSelectedStampLeaves.ready_ren.
 - moved m I ArithmeticSelectedDeclarationHead.inputs_ren.
 - moved m P ArithmeticSelectedStampPrefixSupply.space_ren.
 - moved m D ArithmeticTypedContractumStamps.window_ren.
 - moved m W ArithmeticTypedUniformContractum.target_ren.
 - pose proof (m _ E) as ee;cbn [rename_formula] in ee;rewrite ArithmeticBinaryConstructors.binary_rename in ee;exact ee.
 - exact O.
 - exact J.
 - exact L.
 - exact (lift G X p s f x Z K g m go).
Qed.
End ArithmeticInitialApplicationCopy.
Print Assumptions ArithmeticInitialApplicationCopy.from_window.
