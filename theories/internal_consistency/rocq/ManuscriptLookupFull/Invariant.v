(** An entry at one source digit. The previous digit, extension layout and
    replay widths are hidden; the universe and measured-height cap are public. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews
 ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticLeastModelSubstitution.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptFormationOperator Require Staged Reserve.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticElaboration Require Allocation.
From ManuscriptLookupFull Require Rows Extension Port.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Definition body z n D t g c W V:=And(Le(Workspace.price W)V)
 (And(Le(ArithmeticScopeCarrier.scope_limit(Rows.limit V))z)(Extension.result W V(tj n D t(U g))c)).
Definition template:=body(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 0)(Var 1).
Definition packet z n D t g c:=RoundLogic.locals 2 z template[z;n;D;t;g;c](fun _=>Zero).
Lemma literal z n D t g c a:RoundLogic.call template(RoundLogic.front 2 a++[z;n;D;t;g;c])(fun _=>Zero)=body z n D t g c(a 0)(a 1).
Proof. unfold RoundLogic.call,template,body,Workspace.price,Extension.result;cbn [subst_formula];rewrite ArithmeticTermTowerBounds.iterate_subst,
 ArithmeticScopeCarrier.scope_limit_subst,RoundLogic.locals_sub;reflexivity. Qed.
Lemma small z n D t g c:bounded(packet z n D t g c).
Proof. apply RoundLogic.locals_bounded;unfold template,body;apply bounded_and;[constructor|apply bounded_and;[constructor|apply Extension.small]]. Qed.
Lemma moved z n D t g c f:rename_formula f(packet z n D t g c)=packet(rn f z)(rn f n)(rn f D)(rn f t)(rn f g)(rn f c).
Proof. unfold packet;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma applied z n D t g c f:subst_formula f(packet z n D t g c)=packet(subst_term f z)(subst_term f n)(subst_term f D)(subst_term f t)(subst_term f g)(subst_term f c).
Proof. unfold packet;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Theorem put G z n D t g c W V (larger:le G(Workspace.price W)V)
 (room:le G(ArithmeticScopeCarrier.scope_limit(Rows.limit V))z)(data:derives G(Extension.result W V(tj n D t(U g))c)):
 derives G(packet z n D t g c).
Proof.
 pose(wv:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G W)larger).
 pose(vz:=transitive _ _ _ _ (Staged.store_floor G V)(ArithmeticScopeCarrier.carrier_bound _ _ _ room)).
 eapply(RoundLogic.introduce G 2 z template [z;n;D;t;g;c] (fun _=>Zero) (fun i=>match i with 0=>W|_=>V end)).
 - intros [|i] _;[exact(transitive _ _ _ _ wv vz)|exact vz].
 - rewrite literal;exact(and_intro _ _ _ larger(and_intro _ _ _ room data)).
Qed.
Theorem from_port G q a Y g parent out (full:derives G(Port.result q a Y g parent out)):
 derives G(packet out(a 3)(binary GExtend(a 1)(a 4))Y g parent).
Proof. exact(put _ _ _ _ _ _ _ (Port.receiver q a)(Port.height_width q a)(reflexive _ _)(and_left _ _ _ full)(and_right _ _ _ full)). Qed.
Theorem read G z n D t g c Z (old:derives G(packet z n D t g c))
 (use:forall J f,mv G J f->forall W V,le J W(rn f z)->le J V(rn f z)->
 derives J(body(rn f z)(rn f n)(rn f D)(rn f t)(rn f g)(rn f c)W V)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 2 _ _ _ _ _ old);intros J f m a fits data;cbn [map]in data;rewrite literal in data;
 exact(use _ _ m (a 0)(a 1)(fits 0 ltac:(lia))(fits 1 ltac:(lia))data). Qed.
Theorem typed G z n D t g c (full:derives G(packet z n D t g c)):derives G(Reserve.typed z n D t c).
Proof. eapply(read _ _ _ _ _ _ _ _ full);intros J f m W V w v data;rewrite Reserve.moved.
 exact(Extension.forget _ _ _ _ _ _ _ _ _ (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 J W)(and_left _ _ _ data))
  (and_left _ _ _(and_right _ _ _ data))(and_right _ _ _(and_right _ _ _ data))). Qed.
Print Assumptions small.
Print Assumptions from_port.
Print Assumptions read.
Print Assumptions typed.
