(** Copy an incoming labeled typing, and write a reflexive subject edge at
    the scheduled raw and six widths. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds
 ArithmeticStandardProgressSetup ArithmeticCallSyntax ArithmeticContextInsertionSyntax.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Room Bank.
From ManuscriptPositiveRouting Require HitTyping Settings RoundBudget.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingRows TypingViews ErasureFunctionViews.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptHitFamilies Require Edges.
From ManuscriptHitCaller Require FamilyPath.
From ManuscriptDeletionSeed Require SeedRows.
From ManuscriptHitCommon Require Edge.
From AgreementIntegration Require AgreementRebase.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y:=(derives G(Le x y)).
Definition source (e:env):=SeedRows.capacity(Add(e 12)(e 10)).

Section Scheduled.
Variables (G:list formula)(e:env).
Context (M:derives G(HitTyping.models e))(F:derives G(RoundBudget.funding e)).
Local Definition widths:=and_right _ _ _(and_right _ _ _ M).
Local Definition raw_width:=and_left _ _ _ widths.
Local Definition six_width:=and_left _ _ _(and_right _ _ _ widths).
Local Definition label_width:=and_left _ _ _(and_right _ _ _(and_right _ _ _ widths)).
Definition incoming_width:le G(e 12)(e 20):=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F))))).
Definition old_raw_width:le G(e 10)(e 20):=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F)))).

Lemma copy n D E c s marks T g (input:derives G(HitTyping.incoming e n D E c s marks T g)):
 derives G(HitTyping.pair e n D E c s marks T g).
Proof.
 apply and_intro.
 - exact(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ (Settings.old_raw _ _ M)(Settings.raw _ _ M)
   raw_width (Settings.old_typing _ _ M)(Settings.dest_typing _ _ M)six_width(and_left _ _ _ input)).
 - eapply(Bank.copy_fact _ CertificateLabels.program);[exact label_width|apply reflexive|
   apply ArithmeticStandardProgressSetup.included_identity|exact(Settings.old_labels _ _ M)|
   exact(Settings.dest_labels _ _ M)|exact(and_right _ _ _ input)].
Qed.
Lemma after_source:le G(it 512(source e))(FamilyPath.width(e 20)).
Proof.
 eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact(FamilyPath.funding _ _ _ _ incoming_width old_raw_width)|].
 exact(FamilyPath.after _ _ _ (reflexive G (FamilyPath.width(e 20)))).
Qed.
Lemma raw_room:le G(it 512(source e))(e 2).
Proof.
 eapply right_equality;[apply symmetry;exact(and_left _ _ _ F)|].
 eapply transitive;[exact after_source|apply ArithmeticTermTowerBounds.height_monotone;lia].
Qed.
Lemma six_room:le G(it 512(source e))(e 6).
Proof.
 eapply right_equality;[apply symmetry;exact(and_left _ _ _(and_right _ _ _ F))|].
 eapply transitive;[exact after_source|apply ArithmeticTermTowerBounds.height_monotone;lia].
Qed.
End Scheduled.

Theorem edge G W R H U P V K n s y
 (old:derives G(model W R(Succ W)))(joint:derives G(TypingProgram.model W R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(recv:derives G(TypingProgram.model V P(Succ U)K))
 (raw_room:le G(it 512 W)U)(six_room:le G(it 512 W)V)
 (code:derives G(erases W H n s y)):
 derives G(Edge.rows V K n s s y y (unary ERefl y)).
Proof.
 pose(c:=AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ old dst
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 512 _ _) raw_room) joint recv
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 512 _ _) six_room)code).
 apply and_intro;[exact c|apply and_intro;[exact c|]].
 apply(SignedRows.diagonal _ _ _ _ _ _ _ recv).
 - exact(Edges.scoped G W W H W R U P (reflexive _ _)(reflexive _ _)old joint dst raw_room n s y code).
 - pose(a:=SignedRows.regs[n;y]).
   assert(fit:Workspace.small G a W).
   { intros [|[|i]];first[exact(Workspace.field _ _ _ _ _ 0 code)|exact(Workspace.field _ _ _ _ _ 2 code)|destruct i;apply zero]. }
   pose proof(Workspace.pay G(codes[Var 0;Var 1])a W ltac:(vm_compute;lia)fit)as size.
   rewrite TypingRows.codes_sub in size.
   eapply transitive;[|exact six_room];change(le G(it 256(codes[n;y]))(it(256+256)W)).
   rewrite ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.monotone,size.
Qed.
Print Assumptions copy.
Print Assumptions edge.
