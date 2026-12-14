(** Choose the original application typing and its operand labels, using
    a specified original argument label in the actual first contraction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticSelectedStampPrefixSupply ArithmeticTypedContractumStamps ArithmeticTypedUniformContractum ArithmeticTypingShiftSetup ArithmeticOriginalApplicationOccurrences ArithmeticOriginalApplicationBody ArithmeticInitialApplicationCopy ArithmeticFirstApplicationFixedSource ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformSweepActions.
Module ArithmeticFirstMarkedApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp).
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation inp S X:=(ArithmeticSelectedDeclarationHead.inputs S (prefixes X)(obs X)).
Local Abbreviation space X:=(ArithmeticSelectedStampPrefixSupply.space (prefixes X)(obs X)).
Local Abbreviation win:=ArithmeticTypedContractumStamps.window.
Local Abbreviation target:=ArithmeticTypedUniformContractum.target.
Local Abbreviation first:=ArithmeticInitialApplicationCopy.first.
Local Ltac moved m H L:=let tmp:=fresh in pose proof (m _ H) as tmp;rewrite L in tmp;exact tmp.
Definition continuation G X p s f x l h Z:=forall K g r V C a v,ext G K g->derives K (first (ren g X)(rs g p)(rs g s)(rn g f)(rn g x) r (rn g l)(rn g h) V C a v)->derives K (rename_formula g Z).
Definition lift G X p s f x l h Z K g (m:ext G K g)(go:continuation G X p s f x l h Z):continuation K (ren g X)(rs g p)(rs g s)(rn g f)(rn g x)(rn g l)(rn g h)(rename_formula g Z).
Proof.
 intros J z r V C a v move O;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (go J _ r V C a v (ArithmeticRankedOccurrenceInduction.compose G K J g z m move)).
 unfold first,ArithmeticInitialApplicationCopy.source,ArithmeticOriginalApplicationBody.data,ArithmeticOriginalApplicationBody.labelled,ArithmeticOriginalApplicationOccurrences.origin in O|-*.
 rewrite (ArithmeticUniformSweepActions.row_ext (rs z (rs g p)) (rs (fun i=>z(g i)) p)) in O by (intros;apply rename_term_comp).
 unfold rs in O|-*;cbn beta in O|-*;rewrite ren_comp,!rename_term_comp in O;exact O.
Defined.
Theorem with_argument G X S1 p s f x l h Z (M:derives G (ready X))(I:derives G (inp S1 X))(P:derives G (space X))(D:derives G (win(obs X)s))(W:derives G (target(obs X)p s))(E:derives G (Eq(s 6)(app f x)))
 (L:derives G (payload X (s 0)(s 1)(s 5)(s 4) l h))(go:continuation G X p s f x l h Z):derives G Z.
Proof.
 eapply (ArithmeticOriginalApplicationBody.choose G X S1 s f x Z M I D E);intros K g r m O J A.
 eapply (ArithmeticFirstApplicationFixedSource.with_source K (ren g X)(ArithmeticTypingShiftSetup.rename_parameters g S1)(rs g p)(rs g s)(rn g f)(rn g x)r(rn g l)(rn g h)).
 - moved m M ArithmeticSelectedStampLeaves.ready_ren.
 - moved m I ArithmeticSelectedDeclarationHead.inputs_ren.
 - moved m P ArithmeticSelectedStampPrefixSupply.space_ren.
 - moved m D ArithmeticTypedContractumStamps.window_ren.
 - moved m W ArithmeticTypedUniformContractum.target_ren.
 - apply and_intro;[exact O|apply and_intro;[pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite binary_rename in eq;exact eq|apply and_intro;[exact J|apply and_intro;[exact A|moved m L payload_ren]]]].
 - intros J0 z V C a v mv first0;eapply (lift G X p s f x l h Z K g m go J0 z (rs z r) V C a v mv);exact first0.
Qed.
End ArithmeticFirstMarkedApplication.
Print Assumptions ArithmeticFirstMarkedApplication.with_argument.
