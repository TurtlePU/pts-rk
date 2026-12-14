(** Exact layouts connecting the resource analyser to the fixed native
    residual transport. Analysis is external and output-neutral. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceTypingExpression ResourceResidualTransport
  NamedTemplates NamedBeta.
Import ListNotations.
Module ResourceResidualRealization.
Import CommonCodes Core Structural.
Module R := ResourceResidualTransport.ResourceResidualTransport.
Module E := ResourceExpressionValidity.ResourceExpressionValidity.
Module C := CheckerComparisons.CheckerComparisons.
Module T := ResourceTypingExpression.ResourceTypingExpression.
Module F := InternalComparisonFolds.InternalComparisonFolds.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Fixpoint expand f (es:list C.Expr) := match f with
  |R.Slot i=>nth i es(C.Truth false)|R.Yes=>C.Truth true
  |R.Join a b=>C.Both(expand a es)(expand b es)end.
Definition operands A B S T U e f := [T.type_expression A;T.type_expression B;
  T.type_expression S;T.argument_expression e T A;T.argument_expression f U B].
Theorem source_layout A B S T U e f :
  expand R.source(operands A B S T U e f)=T.duplicate_source_reduced A B S T U e f.
Proof. reflexivity. Qed.
Theorem target_layout A B S T U e f :
  expand R.target(operands A B S T U e f)=T.duplicate_target A B S T U e f.
Proof. reflexivity. Qed.

Fixpoint native f (es:list closed_term) := match f with
  |R.Slot i=>nth i es(app F.leaf(GuardedTables.GuardedTables.point false))
  |R.Yes=>app F.leaf(GuardedTables.GuardedTables.point true)
  |R.Join a b=>app(app F.both(native a es))(native b es)end.
Definition valid e := app(app(app(app F.evaluate e)(𝓤 1))Top)Bottom.
Definition arguments (a b c x y ga gb gc gx gy:closed_term) := [a;b;c;x;y;ga;gb;gc;gx;gy].
Definition applied inverse a b c x y ga gb gc gx gy :=
  NB.apply_spine(R.residual inverse)(arguments a b c x y ga gb gc gx gy).
Theorem applied_typed inverse a b c x y ga gb gc gx gy :
  Typed ε a F.expression -> Typed ε b F.expression -> Typed ε c F.expression ->
  Typed ε x F.expression -> Typed ε y F.expression ->
  Typed ε ga(app E.gen a) -> Typed ε gb(app E.gen b) -> Typed ε gc(app E.gen c) ->
  Typed ε gx(app E.gen x) -> Typed ε gy(app E.gen y) ->
  Typed ε(applied inverse a b c x y ga gb gc gx gy)
    (Arrow(valid(native(if inverse then R.target else R.source)[a;b;c;x;y]))
      (valid(native(if inverse then R.source else R.target)[a;b;c;x;y]))).
Proof.
  intros Ha Hb Hc Hx Hy Hga Hgb Hgc Hgx Hgy.
  unfold applied.
  eapply NB.named_spine_application with(fields:=R.expr_fields)
    (e:=fun _=>None)(F:=R.residual_type inverse)
    (body:=nArrow(E.Valid(R.expression(if inverse then R.target else R.source)))
      (E.Valid(R.expression(if inverse then R.source else R.target)))).
  - unfold R.expr_fields,arguments;cbn[map seq List.app].
    repeat(eapply NB.named_spine_cons;[reflexivity|
      first[exact Ha|exact Hb|exact Hc|exact Hx|exact Hy|
        exact Hga|exact Hgb|exact Hgc|exact Hgx|exact Hgy]|]);constructor.
  - unfold R.residual_type;destruct inverse;
      match goal with |- NT.evaluate ?t ?env = _ =>
        rewrite (NT.evaluate_close t eq_refl 0 env),lift_closed_zero;reflexivity end.
  - destruct inverse;
      cbn[R.expression R.target R.source R.head R.self native valid
        E.Valid E.Eval E.Both E.True E.Leaf
        BranchingCarrierValidity.BranchingCarrierValidity.Holds
        BranchingCarrier.BranchingCarrier.Holds
        NT.evaluate NT.update NT.extend nArrow];
      repeat first[rewrite rename_application|rewrite rename_lift_closed|rewrite lift_closed_zero];
      reflexivity.
  - exact(R.residual_typed inverse).
Qed.
End ResourceResidualRealization.
