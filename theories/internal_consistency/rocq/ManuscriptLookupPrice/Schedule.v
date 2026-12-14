(** The original and previous raw tables are merged at the entering digit.
    The common depth table additionally funds measuring the physical declaration. *)
From SourceInduction Require Import Assembler.
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassBudget.
From ManuscriptWeakPrice Require Physical Splits.
From ManuscriptLookupPublish Require Cost.
From ManuscriptStandaloneWeak Require Input Site.
From ManuscriptArithmeticPass Require Workspace.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition depth:=Workspace.price.
Definition levels:=ArithmeticTermTowerBounds.height
 (Cost.bill(Var 0)(depth(Var 0))(Cost.cap(depth(Var 0))(depth(Var 0)))).
Lemma exact_levels:levels=3108. Proof. reflexivity. Qed.
Lemma supported:levels<=4070. Proof. vm_compute;lia. Qed.
Definition dispatch:=Physical.dispatch levels supported.
Lemma declaration_room G W q (inc:le G W q):le G(Workspace.price W)(depth q).
Proof. exact(ArithmeticTermTowerBounds.monotone 256 _ _ _ inc). Qed.
Lemma old_depth_room G V q (inc:le G V q):le G V(depth q).
Proof. exact(transitive _ _ _ _ inc(ArithmeticTermTowerBounds.increasing 256 G q)). Qed.
Definition fields (q h j:term) i:=match i with 0=>q|1=>h|_=>j end.
Theorem bill G q hd h (decl:le G hd(depth q))(old:le G h(depth q)):
 le G(Cost.bill q(depth q)(Cost.cap hd h))(it levels q).
Proof.
 pose(expr:=Cost.bill(Var 0)(depth(Var 0))(Cost.cap(Var 1)(Var 2))).
 pose(up:=ArithmeticParallelPassBudget.expression_monotone expr G(fields q hd h)
  (fields q(depth q)(depth q)) ltac:(intros [|[|i]];first[exact decl|exact old|apply reflexive])).
 exact(transitive _ _ _ _ up (ArithmeticTermTowerBounds.expression_bound
  (Cost.bill(Var 0)(depth(Var 0))(Cost.cap(depth(Var 0))(depth(Var 0)))) G(fun _=>q)q(fun _=>reflexive G q))).
Qed.
Theorem paid G q R H a z (D:Input.source G q R(depth q)H a)(step:le G(it levels q)z):
 le G(Cost.bill q(depth q)(Site.height a))z.
Proof.
 exact(transitive _ _ _ _ (bill G q(a 8)(a 12)(Workspace.field _ _ _ _ _ 1(Input.charged D))
  (Workspace.field _ _ _ _ _ 1(Input.measured D))) step).
Qed.
Theorem digits G h M b T start old parent q z
 (seg:derives G(ArithmeticTowerSyntax.segment h M b T))
 (gap:le G(ArithmeticTowerFixedIteration.advance 4 old)parent)
 (last:le G(SourceLengths.index 814 start parent)h)
 (lower:derives G(ArithmeticBoundedDigits.digitF T b(SourceLengths.index 814 start old)q))
 (upper:derives G(ArithmeticBoundedDigits.digitF T b(SourceLengths.index 814 start parent)z)):
 le G(it levels q)z.
Proof.
 eapply transitive;[exact(ArithmeticTermTowerBounds.height_monotone levels 3256 ltac:(vm_compute;lia) G q)|].
 exact(ArithmeticSourceWindowBudget.repeated 3256 _ _ _ _ _ _ _ _ _ seg (Splits.blocks 4 _ _ _ _ gap) last lower upper).
Qed.
Print Assumptions bill.
Print Assumptions paid.
Print Assumptions dispatch.
Print Assumptions digits.
