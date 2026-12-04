(** Inspect the processed operator's real erasure derivation. Its physical
    lambda child fixes the body wire sent to the erased substitution. *)
From ManuscriptPricedSubject Require Body Prefix Result.
From ManuscriptHitSubject Require Window Join.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptErasureSubstitute Require Import RawWrites AnswerViews.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallArguments ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation Q:=Double.ceiling. Local Abbreviation le G a b:=(derives G(Le a b)).
Local Abbreviation ap:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Opaque ArithmeticTermTowerBounds.iterate.
Ltac target:=rewrite Result.result_ren,Body.output_ren;unfold Window.width;rewrite ?ArithmeticTermTowerBounds.iterate_rename,?ArithmeticBinaryConstructors.binary_rename.
Theorem selected G z V H W R P K (world:Window.frame G z V H W R P K) n f u x l r v a b g ev ef eu d h
 (D:le G d z)(H0:le G h z)(op:derives G(erases V H n f l))(arg:derives G(erases V H n u r))
 (fn:derives G(erases V H n(lam a b)g))(val':derives G(erases V H n v ev))
 (left:derives G(SignedRows.row V H n ef l g))(right:derives G(SignedRows.row V H n eu r ev))
 (cut:derives G(sub W R Zero v b x))(r0:le G r(Q d))(g0:le G g(Q d))(v0:le G ev(Q d))
 (ef0:le G ef(Q h))(eu0:le G eu(Q h)):
 derives G(Result.result(Window.width z)(K 2)n(ap f u)(ap l r)x(Prefix.output d h)).
Proof.
 eapply(inspect_shape G V R(Succ W)H n elam (SignedRows.regs[Zero;a;b])g _ (Window.joint world)fn).
 intros J j k m N I O [C _];target.
 pose(bound:=ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ I).
 pose(body:=transport_input _ _ _ _ _ _ _ _ (successor _ _ _ N)bound(C 1 _ _ eq_refl)).
 pose(same:=symmetry _ _ _ O).
 eapply(Body.from_body _ _ _ _ _ _ _ _ (Window.move _ _ _ _ _ _ _ _ _ _ m world)
  (rn j n)(rn j f)(rn j u)(rn j x)(rn j l)(rn j r)(rn j v)(rn j a)(rn j b)(rn j ev)(k 4)(rn j ef)(rn j eu)(rn j d)(rn j h)
  (m _ D)(m _ H0)).
 - Join.carried m op.
 - Join.carried m arg.
 - eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply eq_reflexivity|exact same|Join.carried m fn].
 - Join.carried m val'.
 - exact body.
 - eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact same|Join.carried m left].
 - Join.carried m right.
 - Join.carried m cut.
 - exact(m _ r0).
 - exact(left_equality _ _ _ _ same(m _ g0)).
 - exact(m _ v0).
 - exact(m _ ef0).
 - exact(m _ eu0).
Qed.
Print Assumptions selected.
