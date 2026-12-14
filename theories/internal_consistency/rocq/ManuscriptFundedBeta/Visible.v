(** Recover the three actual cut outputs together in the compact syntax
    table. The witness for the full redex is fixed by the original frame. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds
 ArithmeticRawSubstitutionModelSyntax ArithmeticModelCarrier ArithmeticCallArguments.
From ManuscriptCutScope Require Board Tip Rows.
From ManuscriptFundedApplication Require Compact.
From ManuscriptFundedBeta Require Sources.
From ManuscriptFormationGraph Require RuleGraph CutAppGuards.
From ManuscriptArithmeticPass Require Workspace PassFunding.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation sub b H k z x y:=(fact H(Succ b)Substitute[k;z;x;y]).
Definition cuts b H k z (a:env) r U v:=And(sub b H k z(Sources.redex a)r)
 (And(sub b H k z(a 12)U)(sub b H k z(a 13)v)).
Lemma cuts_ren b H k z a r U v f:rename_formula f(cuts b H k z a r U v)=
 cuts(rename_term f b)(rename_term f H)(rename_term f k)(rename_term f z)(act f a)(rename_term f r)(rename_term f U)(rename_term f v).
Proof. unfold cuts;cbn [rename_formula];rewrite !fact_rename;cbn[map];rewrite Sources.redex_ren;reflexivity. Qed.
Lemma fees G W:
 (le G(Board.width W)(it 256 W)*le G(ArithmeticScopeCarrier.scope_limit W)(it 256 W)*
 le G(ArithmeticRawSubstitutionModelSyntax.target(it 256 W))(it 409 W))%type.
Proof.
 pose(pay:=fun t=>ArithmeticTermTowerBounds.expression_bound t G(fun _=>W)W(fun _=>reflexive _ _)).
 repeat split.
 - pose proof(pay(Board.width(Var 0)))as h;rewrite Board.width_sub in h;eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
 - pose proof(pay(ArithmeticScopeCarrier.scope_limit(Var 0)))as h;rewrite ArithmeticScopeCarrier.scope_limit_subst in h;
   eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
 - pose proof(ArithmeticTermTowerBounds.expression_bound(ArithmeticRawSubstitutionModelSyntax.target(Var 0)) G(fun _=>it 256 W)(it 256 W)(fun _=>reflexive _ _))as h.
   rewrite ArithmeticRawSubstitutionModelSyntax.target_subst in h.
   change (le G(ArithmeticRawSubstitutionModelSyntax.target(it 256 W))(it(153+256)W));rewrite ArithmeticTermTowerBounds.iterate_add.
   eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Theorem recover G W R b H Q P S n k z a r U v
 (raw:derives G(model W R(Succ W)))(compact:derives G(model b H(Succ b)))(actual:derives G(model Q P(Succ Q)))
 (board:derives G(model(Board.width W)S(Succ(Board.width W))))
 (fee:le G(it 409 W)b)(old:derives G(RuleGraph.guard W R RuleGraph.beta a))
 (depth:derives G(Eq(a 2)(Succ n)))(index:le G k n)(operand:derives G(fact S(Succ(Board.width W))Scope[n;z]))
 (images:derives G(cuts Q P k z a r U v)):derives G(cuts b H k z a r U v).
Proof.
 eapply(PassFunding.open_original G(it 256 W));intros J f m T dst _.
 rewrite ArithmeticTermTowerBounds.iterate_rename in dst;rewrite cuts_ren.
 pose proof(m _ raw)as src;pose proof(m _ compact)as out;pose proof(m _ actual)as phy;pose proof(m _ board)as bro.
 rewrite model_rename in src,out,phy,bro;cbn[rename_term]in bro;rewrite Board.width_ren in bro.
 pose proof(m _ old)as guard;change (derives J(rename_formula f(RuleGraph.guard W R(CutAppGuards.tag true)a)))in guard.
 rewrite Tip.guard_ren in guard.
 destruct(fees J(rename_term f W))as [[floor1 floor2]fund].
 pose(scopes:=Sources.visible J _ _ _ _ (act f a)src dst(reflexive _ _)floor2 guard).
 pose proof(m _ operand)as op;rewrite fact_rename in op;cbn [map rename_term]in op;rewrite Board.width_ren in op.
 pose(scope:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ floor1 bro dst op).
 pose proof(m _ images)as actions;rewrite cuts_ren in actions.
 pose proof(m _ fee)as debt;cbn [rename_formula]in debt;rewrite ArithmeticTermTowerBounds.iterate_rename in debt.
 pose(comp:=fun x y (s:derives J(fact T(Succ(it 256(rename_term f W)))Scope[rename_term f(a 2);x]))
   (i:derives J(sub(rename_term f Q)(rename_term f P)(rename_term f k)(rename_term f z)x y))=>
   Compact.visible _ _ _ _ _ _ _ _ _ _ x y dst out phy(transitive _ _ _ _ fund debt)(m _ index)scope
   (two_equal _ _ _ _ _ _ _ _ (m _ depth)(eq_reflexivity _ _)s)i).
 apply and_intro;[exact(comp _ _ (and_left _ _ _ scopes)(and_left _ _ _ actions))|].
 apply and_intro;[exact(comp _ _ (and_left _ _ _(and_right _ _ _ scopes))(and_left _ _ _(and_right _ _ _ actions)))|
 exact(comp _ _ (and_right _ _ _(and_right _ _ _ scopes))(and_right _ _ _(and_right _ _ _ actions)))].
Qed.
Print Assumptions recover.
