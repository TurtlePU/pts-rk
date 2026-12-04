(** Install the raw and six donor tables once, immediately after the final
    deletion budget register. The initialized row is at the physical hit. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticFiniteSetActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptCompactPassInput Require Seed.
From ManuscriptDeletionAllocation Require Schedule.
From ManuscriptCompactHit Require Active Children Prepared.
From ManuscriptReachOperand Require Guard.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).

Definition install (p:env) P K i:=match i with 31=>P|32=>K|_=>p i end.
Lemma prefix p P K i (before:i<31):install p P K i=p i.
Proof. unfold install;do 31(destruct i;[reflexivity|]);lia. Qed.
Lemma installed_bank G p next P K (old:Prepared.bank G p next):
 Prepared.bank G (install p P K) next.
Proof.
 destruct old as [six fixed fees widths ready paid];constructor;try assumption.
 intros i stored;rewrite prefix;[exact(paid i stored)|simpl in stored;lia].
Qed.

Definition seeded G p n u Z:=forall J f,moves G J f->forall P K,
 derives J(Guard.at_wire(install(act f p)P K)(rn f n)(rn f u))->derives J(rename_formula f Z).

Theorem start G e a h v F L U N x y cf cu c V H W R D E q T g p Z
 (models:derives G(HitTyping.models e))(site:HitTyping.site G e a h v F L U N x y cf cu c)
 (fund:derives G(subst_formula e(RoundBudget.funding Var)))
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (processed:derives G(typed V H(a 0)D E q U T g))
 (old_room:le G(e 12)(p 0))(seed_room:le G(Seed.base(e 20))(p 30))
 (use:seeded G p (a 0) U Z):derives G Z.
Proof.
 pose(old:=and_left _ _ _(HitTyping.operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ site)).
 pose(depth:=successor_right _ _ _(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 old)old_room)).
 eapply(Active.start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _
  models site fund raw six processed old_room seed_room).
 intros J f mv P K;cbv zeta;intros dst recv init.
 apply(use J f mv P K).
 exact(and_intro _ _ _ (and_intro _ _ _ dst recv)(and_intro _ _ _ (mv _ depth)init)).
Qed.

(** Reserve.with_middle supplies exactly the table bill below.
    Slot 0 is the compact child width and slot 30 is the middle digit. *)
Theorem scheduled G e a h v F L U N x y cf cu c V H W R D E q T g
 mid H0 W0 R0 L0 K0 Rx slots trace Z
 (models:derives G(HitTyping.models e))(site:HitTyping.site G e a h v F L U N x y cf cu c)
 (fund:derives G(subst_formula e(RoundBudget.funding Var)))
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (processed:derives G(typed V H(a 0)D E q U T g))
 (paid:le G(ArithmeticFiniteSetActions.capacity(Succ(Children.width(e 20))))mid)
 (use:let B:=Children.width(e 20) in
   seeded G(Schedule.params mid B H0 W0 R0 L0 K0 Rx slots trace)(a 0) U Z):derives G Z.
Proof.
 pose(B:=Children.width(e 20)).
 pose(p:=Schedule.params mid B H0 W0 R0 L0 K0 Rx slots trace).
 pose proof fund as local;rewrite RoundBudget.fund_sub in local.
 eapply(start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _
   models site fund raw six processed);[| |exact use].
 - eapply transitive;[exact(fst(Children.input_widths G e local))|].
   exact(ArithmeticTermTowerBounds.height_monotone 1312 1824 ltac:(lia) G(e 20)).
 - eapply transitive;[exact(Seed.height G(e 20))|].
   eapply transitive;[exact(ArithmeticTermTowerBounds.height_monotone 3 1824 ltac:(lia) G(e 20))|].
   exact(transitive _ _ _ _ (Prepared.width_price G B)paid).
Qed.
Print Assumptions installed_bank.
Print Assumptions scheduled.
