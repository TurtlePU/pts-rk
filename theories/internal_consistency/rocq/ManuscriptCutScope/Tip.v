(** Read a named numeral and its replacement at the same physical tape digit. *)
From Stdlib Require Import List.
From ManuscriptCutScope Require Board.
From ManuscriptCutTip Require Scoped Step TipState Path.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppGuards CutAppHidden RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticNaturalFunctionality ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticFiniteSetActions ArithmeticCallSyntax
 ArithmeticBoundedDigitSubstitution ArithmeticBinaryConstructors ArithmeticOffsetShiftProgram ArithmeticCheckerRules
 ArithmeticHornInstanceSyntax ArithmeticTypedSourceApplicationRules ArithmeticContextInsertionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Lemma geometry_ren e f:rename_formula f(CutFrames.geometry e)=CutFrames.geometry(mapped(rn f)e).
Proof.
 assert(rep:forall a,RoundLogic.call(CutFrames.geometry Var)[]a=CutFrames.geometry a)
  by(intros;unfold RoundLogic.call;rewrite CutFrames.geometry_sub;reflexivity).
 rewrite <-rep,RoundLogic.call_ren;apply rep.
Qed.
Lemma path_ren mode e T x i y f:rename_formula f(CutSpine.path mode e T x i y)=
 CutSpine.path mode(mapped(rn f)e)(rn f T)(rn f x)(rn f i)(rn f y).
Proof.
 assert(rep:forall a t b k z,RoundLogic.call(CutSpine.path mode(tailvars 4)(Var 0)(Var 1)(Var 2)(Var 3))[t;b;k;z]a=
   CutSpine.path mode a t b k z)by(intros;unfold RoundLogic.call;rewrite CutSpine.path_sub;reflexivity).
 rewrite <-rep,RoundLogic.call_ren;apply rep.
Qed.
Lemma trace_ren e w T seed f:rename_formula f(CutFrames.traces true e w T seed)=
 CutFrames.traces true(mapped(rn f)e)(mapped(rn f)w)(rn f T)(rn f seed).
Proof. unfold CutFrames.traces;cbn [rename_formula];rewrite path_ren;unfold CutSpine.cut_base,CutSpine.state,CutSpine.tip;
 rewrite !ArithmeticTypedSourceApplicationRules.codes_rename;cbn[map];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Opaque fact.
Lemma guard_ren beta W R a f:rename_formula f(RuleGraph.guard W R(CutAppGuards.tag beta)a)=
 RuleGraph.guard(rn f W)(rn f R)(CutAppGuards.tag beta)(mapped(rn f)a).
Proof. destruct beta;unfold RuleGraph.guard;
 cbn[CutAppGuards.tag RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application
  ArithmeticCheckerRules.rule_beta make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn[rename_formula];
 rewrite !ArithmeticFiniteSetActions.member_rename;cbn [rename_term];rewrite !ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition account G e w T seed base n R
 (geo:derives G(CutFrames.geometry e))(src:derives G(raw(e 1)(e 2)))(dst:derives G(raw(e 5)(e 6)))
 (small:derives G(raw(Scoped.width(e 1))R))(fee:derives G(Le(Board.price(e 1))(e 7)))
 (word:derives G(Le(CutSpine.word e)(e 5)))(root_num:derives G(row(e 1)(e 2)Natural[e 12;base]))
 (root_scope:derives G(row(e 1)(e 2)Scope[base;e 16]))(spine:derives G(CutFrames.traces true e w T seed))
 (length:derives G(Le(w 5)(e 1)))(at_tip:derives G(row(e 5)(e 6)Natural[w 2;n])):
 derives G(Scoped.account(e 1)R(w 5)n(w 4)).
Proof.
 pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 7))word).
 pose(room:=transitive _ _ _ _ (snd(Board.prices G(e 1)))(transitive _ _ _ _ fee bq)).
 pose(bank:=and_intro _ _ _ dst(and_intro _ _ _ small(and_intro _ _ _ room word))).
 pose(trace:=and_right _ _ _ spine).
 pose(state:=Path.from_path G e R T(w 5)(CutSpine.tip w)base bank geo src length root_num root_scope trace).
 eapply(TipState.read G e w R T(w 5)n dst state);[|exact at_tip].
 exact(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _ trace)))).
Qed.
Theorem align G beta e w a n (g:derives G(RuleGraph.guard(e 1)(e 2)(CutAppGuards.tag beta)a))
 (src:derives G(raw(e 1)(e 2)))(dst:derives G(raw(e 5)(e 6)))(room:derives G(Le(e 1)(e 5)))
 (same:derives G(Eq(a 0)(w 0)))(old_tip:derives G(row(e 5)(e 6)Natural[w 0;Succ n])):
 derives G(Eq(a 2)(Succ n)).
Proof.
 pose(physical:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ room src dst(Board.original_number _ _ _ _ _ g)).
 exact(ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ dst
   (two_equal _ _ _ _ _ _ _ _ same(eq_reflexivity _ _)physical)old_tip).
Qed.
Print Assumptions account.
Print Assumptions align.
