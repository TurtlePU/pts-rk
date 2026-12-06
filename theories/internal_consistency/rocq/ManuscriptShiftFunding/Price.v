(** Price both private taggers, the full-offset model and the exported raw
    shift against the original variable's serialized child list. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticFiniteSetActions
 ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticTowerFixedIteration ArithmeticParallelPassBudget ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSourceWindowBudget.
From SourceInduction Require SourceLengths.
From ManuscriptStandaloneWeak Require Input Site.
From ManuscriptFundedBoard Require Board.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptLookupPublish Require Cost.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptShiftNodes Require Graph.
From ManuscriptShiftFunding Require Syntax.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptWeakPrice Require Splits.
From ManuscriptShiftComparison Require Offset.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation cap B:=(ArithmeticFiniteSetActions.capacity(Succ B)).
Definition bill q V h :=
 let W:=Cost.donor q V in let Q:=Board.Q W h in
 Add(Cost.bill q V h)
 (Add(Graph.bill W Q)(Add(cap(Storage.ceiling W))(Add(cap(Storage.ceiling Q))(Offset.bill q)))).
Definition term_at q hd h:=bill q(Schedule.depth q)(Cost.cap hd h).
Definition upper q:=term_at q(Schedule.depth q)(Schedule.depth q).
Definition levels:=ArithmeticTermTowerBounds.height(upper(Var 0)).
Eval vm_compute in levels.
Lemma room:levels<=3256. Proof. vm_compute;lia. Qed.
Lemma subst_bill q V h f : subst_term f (bill q V h)=bill(subst_term f q)(subst_term f V)(subst_term f h).
Proof. unfold bill;cbn [subst_term];rewrite Syntax.original,Syntax.observing,!Syntax.cap,!TagPackets.ceiling_sub,Syntax.shifted;
 rewrite !Syntax.raw,!Syntax.donor;reflexivity. Qed.
Lemma subst_term_at q hd h f:subst_term f(term_at q hd h)=term_at(subst_term f q)(subst_term f hd)(subst_term f h).
Proof. unfold term_at;rewrite subst_bill;unfold Schedule.depth,Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma subst_upper q f:subst_term f(upper q)=upper(subst_term f q).
Proof. unfold upper;rewrite subst_term_at;unfold Schedule.depth,Workspace.price;rewrite !ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Theorem priced G q hd h (decl:le G hd(Schedule.depth q))(old:le G h(Schedule.depth q)):
 le G(term_at q hd h)(it levels q).
Proof.
 pose(expr:=term_at(Var 0)(Var 1)(Var 2)).
 pose(grow:=ArithmeticParallelPassBudget.expression_monotone expr G
   (Schedule.fields q hd h)(Schedule.fields q(Schedule.depth q)(Schedule.depth q))
   ltac:(intros [|[|i]];first[exact decl|exact old|apply reflexive])).
 pose proof(ArithmeticTermTowerBounds.expression_bound (upper(Var 0)) G(fun _=>q)q(fun _=>reflexive G q)) as high.
 unfold expr in grow. rewrite !subst_term_at in grow. rewrite subst_upper in high.
 exact(transitive _ _ _ _ grow high).
Qed.
Theorem at_source G q R H a z (D:Input.source G q R(Schedule.depth q)H a)
 (step:le G(it levels q)z):le G(bill q(Schedule.depth q)(Site.height a))z.
Proof.
 exact(transitive _ _ _ _ (priced G q(a 8)(a 12)(Workspace.field _ _ _ _ _ 1(Input.charged D))
   (Workspace.field _ _ _ _ _ 1(Input.measured D)))step).
Qed.
Print Assumptions room.
Print Assumptions at_source.
Theorem digits G h M b T start old parent q z
 (seg:derives G(ArithmeticTowerSyntax.segment h M b T))
 (gap:le G(ArithmeticTowerFixedIteration.advance 4 old)parent)
 (last:le G(SourceLengths.index 814 start parent)h)
 (lower:derives G(ArithmeticBoundedDigits.digitF T b(SourceLengths.index 814 start old)q))
 (upper_digit:derives G(ArithmeticBoundedDigits.digitF T b(SourceLengths.index 814 start parent)z)):
 le G(it levels q)z.
Proof.
 eapply transitive;[exact(ArithmeticTermTowerBounds.height_monotone levels 3256 room G q)|].
 exact(ArithmeticSourceWindowBudget.repeated 3256 _ _ _ _ _ _ _ _ _ seg (Splits.blocks 4 _ _ _ _ gap) last lower upper_digit).
Qed.
Print Assumptions digits.
