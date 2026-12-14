(** Two Code calls and the priced Tree can be recovered in a receiver
    independently of the size of the donor tables. *)
From ManuscriptPricedSubject Require Result.
From ManuscriptPricedLift Require Endpoint.
From ManuscriptCompactGuards Require Guards.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptSourceSix Require Import SignedRows.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G s t:=(derives G(Le s t)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Local Ltac original mv h:=let p:=fresh in pose proof(mv _ h)as p;rewrite model_rename in p;exact p.
Local Ltac joint mv h:=let p:=fresh in pose proof(mv _ h)as p;rewrite model_ren in p;exact p.
Local Ltac room mv h:=let p:=fresh in pose proof(mv _ h)as p;cbn [rename_formula]in p;unfold Guards.width in p;
 rewrite ArithmeticTermTowerBounds.iterate_rename in p;exact p.
Lemma signed G W R V H U P X K B n l y b
 (old:derives G(raw W R))(ty:derives G(six V H W R))(dst:derives G(raw U P))(recv:derives G(six X K U P))
 (wu:le G(Guards.width B)U)(wx:le G(Guards.width B)X)(dn:le G n B)(db:le G b B)
 (path:derives G(Endpoint.answer V H n b l y)):derives G(Endpoint.answer X K n b l y).
Proof.
 eapply Endpoint.open_answer;[exact path|];intros J f mv e paid source;rewrite Endpoint.answer_ren.
 apply(ManuscriptPricedLift.Endpoint.put _ _ _ _ _ _ _ e paid).
 eapply(Guards.signed J (rn f V)(rn f H)(rn f W)(rn f R)(rn f U)(rn f P)(rn f X)(rn f K)(rn f B));
 [original mv old|joint mv ty|original mv dst|joint mv recv|room mv wu|room mv wx|exact(mv _ dn)|
 exact(transitive _ _ _ _ paid(mv _ db))|exact source].
Qed.
Theorem copy G W R V H U P X K B n s l t b
 (old:derives G(raw W R))(ty:derives G(six V H W R))(dst:derives G(raw U P))(recv:derives G(six X K U P))
 (wu:le G(Guards.width B)U)(wx:le G(Guards.width B)X)(dn:le G n B)(ds:le G s B)(dt:le G t B)(db:le G b B)
 (path:derives G(Result.result V H n s l t b)):derives G(Result.result X K n s l t b).
Proof.
 eapply Result.read;[exact path|];intros J f mv y first last edge;rewrite Result.result_ren.
 pose(B':=rn f B).
 assert(o:derives J(raw(rn f W)(rn f R)))by(original mv old).
 assert(t1:derives J(six(rn f V)(rn f H)(rn f W)(rn f R)))by(joint mv ty).
 assert(r:derives J(raw(rn f U)(rn f P)))by(original mv dst).
 assert(t2:derives J(six(rn f X)(rn f K)(rn f U)(rn f P)))by(joint mv recv).
 assert(w1:le J(Guards.width B')(rn f U))by(room mv wu).
 assert(w2:le J(Guards.width B')(rn f X))by(room mv wx).
 pose(code:=fun u v (pay:le J u B')=>Guards.code J _ _ _ _ _ _ _ _ B'(rn f n)u v o t1 r t2 w1 w2(mv _ dn)pay).
 apply(Result.put _ _ _ _ _ _ _ _ y (code _ _ (mv _ ds) first)(code _ _ (mv _ dt) last)).
 exact(signed J _ _ _ _ _ _ _ _ B' _ _ _ _ o t1 r t2 w1 w2(mv _ dn)(mv _ db)edge).
Qed.
Print Assumptions copy.
