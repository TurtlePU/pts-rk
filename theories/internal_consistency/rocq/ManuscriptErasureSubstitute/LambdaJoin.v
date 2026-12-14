From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticBinaryConstructors.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import Frame Geometry Services RawWrites Answer AnswerViews ChildrenAnswers.
From ManuscriptErasureSubstitute Require Nodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Theorem assemble G e n k w v A B b ann x (F:derives G(frame e))
 (depth:derives G(Le n(e 10)))(asize:derives G(Le A(e 10)))(bsize:derives G(Le B(e 10)))
 (ksize:derives G(Le k(e 10)))(wsize:derives G(Le w(e 10)))(scope:derives G(scoped(e 22)(e 23)n w))
 (link:derives G(shifted(e 14)(e 15)w v))(as_len:derives G(Le ann(e 10)))
 (left:derives G(erases(e 12)(e 13)n A ann))(sr:derives G(sub(e 10)(e 11)(Succ k)v b x))
 (right:derives G(erases(e 12)(e 13)(Succ n)B x)):
 derives G(result(e 20)(e 21)(e 12)(e 13)n k w(lam dummy b)(lam A B)).
Proof.
 pose(fee:=larger_price _ _ _ _ (grow G e 2 5 ltac:(lia)F)(get _ _ target_price F)).
 eapply(Nodes.abstraction G(e 20)(e 21)(e 12)(e 13)(e 10)n k w (get _ _ target_raw F)(get _ _ target_six F)
   fee(transitive _ _ _ _ fee(get _ _ target_six_width F))v A B b ann x).
 - apply(slots _ _ [k;w;v;b;x]);exact(ksize,(wsize,(within _ _ _ _ _ 1 sr,(within _ _ _ _ _ 2 sr,(within _ _ _ _ _ 3 sr,tt))))).
 - apply(slots _ _ [n;A;B;ann;x]);exact(depth,(asize,(bsize,(as_len,(within _ _ _ _ _ 3 sr,tt))))).
 - exact(Services.copy G e 3 6 _ _ ltac:(lia)ltac:(lia)F link).
 - exact(unary_code G e n w 6 ltac:(lia)F scope).
 - exact(Services.literal G e 2 6 ltac:(vm_compute;lia)ltac:(lia)F).
 - exact(Services.copy G e 2 6 _ _ ltac:(lia)ltac:(lia)F sr).
 - exact left.
 - exact right.
Qed.
Theorem join G e n k w v A B a b (F:derives G(frame e))(depth:derives G(Le n(e 10)))
 (asize:derives G(Le A(e 10)))(bsize:derives G(Le B(e 10)))
 (scope:derives G(scoped(e 22)(e 23)n w))(link:derives G(shifted(e 14)(e 15)w v))
 (left:derives G(result(e 10)(e 11)(e 12)(e 13)n k w a A))
 (right:derives G(result(e 10)(e 11)(e 12)(e 13)(Succ n)(Succ k)v b B)):
 derives G(result(e 20)(e 21)(e 12)(e 13)n k w(lam dummy b)(lam A B)).
Proof.
 eapply(read_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ left right);intros J f x y mv sl cl sr cr.
 rewrite result_ren;unfold lam;rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ F)as fee;rewrite frame_ren in fee.
 pose proof(mv _ scope)as sc;rewrite scope_ren in sc.
 pose proof(mv _ link)as s;unfold shifted,original in s;rewrite fact_rename in s.
 exact(assemble J(Frame.mapped(rn f)e)_ _ _ _ _ _ _ _ _ fee(mv _ depth)(mv _ asize)(mv _ bsize)
  (within _ _ _ _ _ 0 sl)(within _ _ _ _ _ 1 sl)sc s(within _ _ _ _ _ 3 sl)cl sr cr).
Qed.
Print Assumptions join.
