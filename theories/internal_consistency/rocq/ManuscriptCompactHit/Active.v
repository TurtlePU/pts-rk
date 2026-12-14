(** Keep one operand-erasure donor throughout the binder descent. The hit
    initializes it from the processed typing and physical operand pass. *)
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticAdditionCancellation
 ArithmeticNumericEnvelopes ArithmeticNaturalTotality ArithmeticEquality ArithmeticSuccessorDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptCompactPassInput Require Seed HitOperand.
From ManuscriptCompactDonor Require Processed.
From ManuscriptErasureLifting Require Donor.
From ManuscriptDeletionInitial Require Initial.
From ManuscriptDeletionConversion Require OperandDonor Bank.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation width:=OperandDonor.width.
Local Abbreviation le G x y:=(derives G(Le x y)).

Lemma open_witness G p K n u Z (held:derives G(Initial.initialized p K n u))
 (use:forall J f,moves G J f->forall y,derives J(OperandDonor.held(act f p)(rn f K)(rn f n)(rn f u)y)->
 derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact held|].
 exact(use _ S(ArithmeticSourceModelWitnesses.under_binder G _)(Var 0)(and_right _ _ _(here _ _))). Qed.
Local Ltac move_raw mv old :=
 let h:=fresh in pose proof(mv _ old)as h;rewrite model_rename in h;cbn [rename_term]in h;
 try rewrite OperandDonor.width_ren in h;exact h.
Local Ltac move_six mv old :=
 let h:=fresh in pose proof(mv _ old)as h;rewrite TypingViews.model_ren in h;cbn [rename_term]in h;
 try rewrite OperandDonor.width_ren in h;exact h.

Theorem start G e a h v F L U N x y cf cu c V H W R D E q T g p Z
 (models:derives G(HitTyping.models e))(site:HitTyping.site G e a h v F L U N x y cf cu c)
 (fund:derives G(subst_formula e(RoundBudget.funding Var)))
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (processed:derives G(typed V H(a 0)D E q U T g))
 (old_room:le G(e 12)(p 0))(seed_room:le G(Seed.base(e 20))(p 30))
 (use:forall J f,moves G J f->forall P K,let w:=width(act f p) in
 derives J(model w P(Succ w))->derives J(TypingProgram.model w P(Succ w)K)->
 derives J(Initial.initialized(act f p)K(rn f(a 0))(rn f U))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(cost:=HitOperand.price G e a h v F L U N x y cf cu c models site V H W R D E q T g raw six processed fund).
 pose(small:=transitive _ _ _ _ cost(transitive _ _ _ _ seed_room(ArithmeticAdditionCancellation.extend_right _ (p 30)(a 0)))).
 pose(old:=and_left _ _ _(HitTyping.operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ site)).
 pose(depth:=successor_right _ _ _(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 old)old_room)).
 eapply(Donor.aux G(width p));intros J f mv P K dst recv;rewrite OperandDonor.width_ren in dst,recv.
 apply(use J f mv P K dst recv).
 eapply(Processed.from_typing J(act f p)(rn f V)(rn f H)(rn f W)(rn f R)P K(rn f(a 0))(rn f D)(rn f E)(rn f q)(rn f U)(rn f T)(rn f g)).
 - move_raw mv raw.
 - move_six mv six.
 - pose proof(mv _ processed)as t;unfold typed in t;rewrite fact_rename in t;exact t.
 - exact dst.
 - exact recv.
 - exact(mv _ depth).
 - pose proof(mv _ small)as b;cbn [rename_formula]in b;rewrite ArithmeticNaturalTotality.ambient_rename in b;exact b.
Qed.

Theorem enter G p P K W R n k t u
 (dst:derives G(model(width p)P(Succ(width p))))(recv:derives G(TypingProgram.model(width p)P(Succ(width p))K))
 (raw:derives G(model W R(Succ W)))(cut:le G k n)(depth:le G n(p 0))
 (init:derives G(Initial.initialized p K n t))(shift:derives G(Donor.graph W R k t u)):
 derives G(Initial.initialized p K(Succ n)u).
Proof.
 eapply(open_witness _ _ _ _ _ _ init);intros J f mv y hy;rewrite Initial.initialized_ren.
 eapply(OperandDonor.advance J(act f p)(rn f P)(rn f K)(rn f W)(rn f R)(rn f n)(rn f k)(rn f t)y(rn f u)).
 - move_raw mv dst.
 - move_six mv recv.
 - move_raw mv raw.
 - exact(mv _ cut).
 - exact(mv _ depth).
 - exact hy.
 - pose proof(mv _ shift)as s;unfold Donor.graph in s;rewrite fact_rename in s;exact s.
 - intros I g' _ v _ h;rewrite Initial.initialized_ren;exact(Initial.put _ _ _ _ _ v h).
Qed.
Theorem use G p w P K Z
 (ready:derives G(Bank.ready p))(raw:derives G(model(width p)P(Succ(width p))))
 (six:derives G(TypingProgram.model(width p)P(Succ(width p))K))(depth:le G(w 1)(Succ(p 0)))
 (init:derives G(Initial.initialized p K(w 1)(w 5)))
 (go:forall J f,moves G J f->forall y,Bank.live J(act f p)(act f w)y->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(open_witness _ _ _ _ _ _ init);intros J f mv y h;apply(go J f mv y).
 apply(OperandDonor.at_site J(act f p)(act f w)(rn f P)(rn f K)y).
 - pose proof(mv _ ready)as r;rewrite Bank.ready_ren in r;exact r.
 - move_raw mv raw.
 - move_six mv six.
 - exact(mv _ depth).
 - exact h.
Qed.
Print Assumptions start.
Print Assumptions enter.
Print Assumptions use.
