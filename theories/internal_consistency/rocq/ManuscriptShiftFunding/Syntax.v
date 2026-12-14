(** Algebraic substitution through the cost expressions keeps the kernel
    check independent of the expanded sizes of the tower terms. *)
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticFiniteSetActions
 ArithmeticOffsetShiftEnvelopes ArithmeticScopeCarrier ArithmeticInterchangeCarrier ArithmeticOffsetScopeOperations ArithmeticCallSyntax.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptFormationGraph Require GraftBudget.
From ManuscriptFundedBoard Require Board.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptStandaloneWeak Require Allocate.
From ManuscriptLookupPublish Require Cost.
From ManuscriptArithmeticDecoration Require Storage TagPackets.
From ManuscriptShiftNodes Require Space Graph.
From ManuscriptShiftComparison Require Offset.
From ManuscriptShiftSyntax Require Recover.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Local Abbreviation st:=subst_term.
Lemma donor q V f:st f(Cost.donor q V)=Cost.donor(st f q)(st f V).
Proof. unfold Cost.donor,Allocate.width,Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_subst;
 cbn [subst_term];rewrite !ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma graft W h f:st f(GraftBudget.limit W h)=GraftBudget.limit(st f W)(st f h).
Proof. reflexivity. Qed.
Lemma raw W h f:st f(Board.Q W h)=Board.Q(st f W)(st f h).
Proof. unfold Board.Q;cbn [subst_term];rewrite graft;unfold Board.b,Workspace.price;rewrite !ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma depth W h f:st f(Board.V W h)=Board.V(st f W)(st f h).
Proof. unfold Board.V,Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_subst,raw;reflexivity. Qed.
Lemma cap B f:st f(ArithmeticFiniteSetActions.capacity(Succ B))=ArithmeticFiniteSetActions.capacity(Succ(st f B)).
Proof. reflexivity. Qed.
Lemma original q V h f:st f(Cost.bill q V h)=Cost.bill(st f q)(st f V)(st f h).
Proof. unfold Cost.bill,StagePrice.cost;rewrite ArithmeticScopeCarrier.scope_limit_subst,cap,depth,donor;reflexivity. Qed.
Lemma observing W Q f:st f(Graph.bill W Q)=Graph.bill(st f W)(st f Q).
Proof. unfold Graph.bill,Space.width,Workspace.price,Space.fields;rewrite cap,ArithmeticTermTowerBounds.iterate_subst;
 cbn [subst_term];rewrite !TagPackets.ceiling_sub;reflexivity. Qed.
Lemma completion B f : st f(Recover.completion B)=Recover.completion(st f B).
Proof. unfold Recover.completion,ArithmeticInterchangeCarrier.limit,ArithmeticOffsetScopeOperations.limit,Recover.images;
 cbn [subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;cbn [List.map subst_term];
 rewrite !ArithmeticOffsetShiftEnvelopes.limit_subst;reflexivity. Qed.
Lemma shifted q f:st f(Offset.bill q)=Offset.bill(st f q).
Proof. unfold Offset.bill,Offset.scope;rewrite completion,ArithmeticScopeCarrier.scope_limit_subst,TagPackets.ceiling_sub;reflexivity. Qed.
