(** Physical prices for changing a signed classifier after telescope
    deletion at one round.  Both source table widths are at most the
    incoming digit. The destination uses the recorded raw and six widths. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionModelSyntax ArithmeticTermTowerBounds
 ArithmeticScopeCarrier ArithmeticModelCarrier.
From ManuscriptPassSignedWalk Require Allocation Frame.
From ManuscriptPassSignedCut Require PaidStep EndpointScopes.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptProbeDepth Require ScopeNodes.
From AgreementIntegration Require AgreementApplicationBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation height:=ArithmeticTermTowerBounds.height.
Local Abbreviation target:=ArithmeticRawSubstitutionModelSyntax.target.
Definition basis:=it 153. Definition base:=it 768.
Definition regs v S H W R B P K n u i := nth i
 [base v;S;H;W;R;it 1280 v;P;it 1536 v;K;S;basis v;B;n;u] Zero.
Lemma scope G s v (small:derives G (Le s v)):derives G (Le (ArithmeticScopeCarrier.scope_limit s) (basis v)).
Proof. pose proof (ArithmeticTermTowerBounds.expression_bound (ArithmeticScopeCarrier.scope_limit (Var 0))
 G (fun _=>s) v (fun _=>small)) as a;rewrite ArithmeticScopeCarrier.scope_limit_subst in a.
 eapply transitive;[exact a|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]. Qed.
Lemma machine G v:derives G (Le (target (basis v)) (it 409 v)).
Proof. pose proof (ArithmeticTermTowerBounds.expression_bound (target (Var 0)) G (fun _=>basis v) (basis v)
 (fun _=>reflexive _ _)) as d;rewrite ArithmeticRawSubstitutionModelSyntax.target_subst in d.
 change (derives G (Le (target (basis v)) (it (256+153) v)));rewrite ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[exact d|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]. Qed.
Lemma receipt G v s (small:derives G (Le s v)):
 derives G (Le (Workspace.price (PaidStep.cap (base v) s)) (it 1536 v)).
Proof.
 set (a:=fun i:nat=>match i with 0=>base v|_=>s end).
 assert (fit:forall i,derives G (Le (a i) (base v))).
 { intros [|i];[apply reflexive|eapply transitive;[exact small|apply ArithmeticTermTowerBounds.increasing]]. }
 pose proof (ArithmeticTermTowerBounds.expression_bound (PaidStep.cap (Var 0) (Var 1)) G a (base v) fit) as d.
 unfold PaidStep.cap in d;rewrite AgreementApplicationBudget.capacity_sub in d.
 change (derives G (Le (it 256 (PaidStep.cap (base v) s)) (it (256+(512+768)) v))).
 rewrite ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.monotone.
 rewrite ArithmeticTermTowerBounds.iterate_add;eapply transitive;[exact d|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Theorem fund G v S H W R B P K n u (six:derives G (TypingProgram.model S R (Succ W) H))
 (raw:derives G (model W R (Succ W))) (source:derives G (model (basis v) B (Succ (basis v))))
 (dest:derives G (model (it 1280 v) P (Succ (it 1280 v))))
 (joint:derives G (TypingProgram.model (it 1536 v) P (Succ (it 1280 v)) K))
 (w:derives G (Le W v)) (s:derives G (Le S v)):
 derives G (Allocation.funded (regs v S H W R B P K n u)).
Proof.
 pose (bw:=transitive _ _ _ _ w (ArithmeticTermTowerBounds.increasing 153 G v)).
 assert (sc:derives G (EndpointScopes.resources (Frame.origin (regs v S H W R B P K n u)))).
 { apply and_intro;[|exact (scope G W v w)];apply and_intro;[exact six|apply and_intro;[exact raw|apply and_intro]];
   [exact source|exact (and_intro _ _ _ bw (scope G S v s))]. }
 apply and_intro;[exact sc|apply and_intro;[exact dest|apply and_intro;[exact joint|apply and_intro]]].
 - eapply transitive;[apply (ArithmeticTermTowerBounds.monotone 153),machine|].
   rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia.
 - apply and_intro.
   + eapply transitive;[apply (ArithmeticTermTowerBounds.monotone 256),machine|].
     rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia.
   + apply and_intro;[exact (receipt G v S s)|apply and_intro;[apply reflexive|
     exact (transitive _ _ _ _ s (ArithmeticTermTowerBounds.increasing 768 G v))]].
Qed.
Print Assumptions fund.
