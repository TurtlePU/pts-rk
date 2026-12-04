(** The previous source stage bounds all selected registers, including the
    child's physical certificate. Pay once for the paired six/label write. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows.
From ManuscriptArithmeticDecoration Require SubjectTags RuleStorage TagPackets Storage.
From ManuscriptArithmeticEquations Require EquationRows.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Import Pricing Writes.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition width:=ArithmeticTermTowerBounds.iterate 256.

Theorem write G B W R V H L K k a h j
 (six:derives G(TypingProgram.model V R(Succ W)H))(labels:derives G(CertificateLabels.model L K))
 (vfit:derives G(Le(width B)V))(lfit:derives G(Le(width B)L))
 (regs:Workspace.small G a B)(hfit:derives G(Le h B))(jfit:derives G(Le j B))
 (inner:derives G(EquationRows.rows H(Succ V)(recursive_rows(Pricing.rule k)a)))
 (outer:derives G(EquationRows.rows R(Succ W)(TypingProgram.original(Pricing.rule k)a)))
 (marks:derives G(CertificateLabels.premises L K k(Pricing.label_regs k a h j))):
 derives G(Writes.written_pair V H L K k a h j).
Proof.
 assert (bound:forall i,i<TypingRows.arity(Pricing.rule k)->derives G(Le(a i)(ArithmeticTermTowerBounds.iterate 32 B)))
 by(intros i _;eapply transitive;[apply regs|apply ArithmeticTermTowerBounds.increasing]).
 pose (mark:=Writes.label_fields G B k a h j bound hfit jfit).
 apply and_intro.
 - assert (addr:derives G(Le(Writes.six_addr k a)V)) by(eapply transitive;[rewrite <-Writes.six_sub;apply Writes.fits;[apply Writes.six_height|exact bound]|exact vfit]).
   pose(proof:=TypingRows.install G V R(Succ W)H(Pricing.rule k)a six ltac:(intros i _;eapply transitive;[apply regs|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact vfit]])
    inner outer ltac:(destruct k;apply eq_reflexivity) addr).
   destruct k;exact proof.
 - rewrite <-(Pricing.cert_same k a h j);eapply CertificateLabels.install;[exact labels| |exact marks|].
   + intros i limit;eapply transitive;[exact(mark i limit)|eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone with(j:=256);lia|exact lfit]].
   + eapply (transitive G _ (width B) _);[change(derives G(Le(Writes.label_addr k(Pricing.label_regs k a h j))(width B)));
     rewrite <-Writes.label_sub;apply Writes.fits;[apply Writes.label_height|exact mark]|exact lfit].
Qed.

Definition tagged W T k r :=TagPackets.ready_formula W T (SubjectTags.node k r)(SubjectTags.data k r)(SubjectTags.marks k r).
Lemma source G W T k r (M:derives G(SubjectTags.model(Storage.ceiling W)T))
 (room:derives G(Le(SubjectTags.node k r)W))(children:RuleStorage.previous G W T k r):
 derives G(tagged W T k r).
Proof.
 destruct(RuleStorage.seal G W T k r M room children)as [row one two].
 exact(and_intro _ _ _ row(and_intro _ _ _ one two)).
Qed.
Print Assumptions write.
