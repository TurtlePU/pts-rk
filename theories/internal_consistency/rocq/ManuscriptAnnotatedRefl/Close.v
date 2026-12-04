(** Write the literal ERefl key at the receiving digit. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedRefl Require State.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptErasureScope Require Scope.
From ManuscriptErasureShift Require DigitRoom.
From ManuscriptFinalConv Require Evidence.
From ManuscriptDeletionSeed Require SeedRows.
From AgreementIntegration Require AgreementRebase.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticTreeCodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Definition price G B n y (N:le G n B)(Y:le G y B):le G(SignedRows.price[n;y])(it 512 B).
Proof.
 pose(a:=fun i=>nth i[n;y]Zero). assert(ok:forall i,le G(a i)B)by(intros [|[|i]];[exact N|exact Y|destruct i;apply zero]).
 eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound (SignedRows.price[Var 0;Var 1]) G a B ok)|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma key G B y (Y:le G y B):le G(unary ERefl y)(it 512 B).
Proof. eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound (unary ERefl(Var 0)) G(fun _=>y)B(fun _=>Y))|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.
Theorem write G b r h W R V H z n x y u
 (src:derives G(raw b r))(old:derives G(TypingProgram.model b r(Succ b)h))
 (raw':derives G(raw W R))(recv:derives G(TypingProgram.model V R(Succ W)H))
 (pay:le G(it 512 b)z)(ow:le G z W)(ov:le G z V)
 (agree:derives G(Eq x y))(left:derives G(fact h(Succ b)Code[n;x;u])):
 derives G(Evidence.packet V H z n x y).
Proof.
 pose(bz:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 512 G b)pay).
 pose(bw:=transitive _ _ _ _ bz ow). pose(bv:=transitive _ _ _ _ bz ov).
 pose(used:=AgreementRebase.store G b r b h W R V H Code[n;x;u] src raw' bw old recv bv left).
 pose(scope:=Scope.scope G b h b r W R old src raw' bw
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 256 512 ltac:(lia) G b)(transitive _ _ _ _ pay ow))
   (transitive _ _ _ _ (DigitRoom.room G b)(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 7 512 ltac:(lia)G b)(transitive _ _ _ _ pay ow))) n x u left).
 pose(un:=Payment.within _ _ _ _ _ 2 left).
 pose(pp:=price _ b n u(Payment.within _ _ _ _ _ 0 left)un).
 exact(Evidence.put _ _ _ _ _ _ _ u u (unary ERefl u) used
  (ErasureFunctionViews.transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _) agree used)
  (SignedRows.diagonal _ _ _ _ _ _ _ recv scope(transitive _ _ _ _ pp(transitive _ _ _ _ pay ov)))
  (transitive _ _ _ _(key G b u un)pay)).
Qed.
Print Assumptions write.
