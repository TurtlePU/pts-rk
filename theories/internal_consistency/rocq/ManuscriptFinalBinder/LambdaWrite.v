(** Pay for the literal abstraction certificate using the body port's digit. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalBinder Require Body LambdaAgreement Fees Install Write.
From ManuscriptFinalWalk Require Main.
From ManuscriptFinalRoot Require ContextRoom.
From ManuscriptFinalSort Require Universe.
From ManuscriptWholePair Require Schema Walk Request.
From ManuscriptSourceTyping Require FormationSites PhysicalWrites.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptDomainChoice Require Domain.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation t:=Schema.trace.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation op:=SubjectTags.lambda_case.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Section Node.
Context {G e c v a b}(world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v op a b)(guard:Main.guard G e v).
Definition numbers:=Install.lambda_numbers _ _ _ _ (SelectedNode.premises site).
Theorem post z u q B bh S0 level rank (port:Body.live G e v a b z u q)
 (fam:derives G(Domain.rows(t e)(e 1)(a 3)(ext(a 1)(a 4))(a 5)(a 8)(b 9)B bh(a 10)))
 (mid:derives G(model(it 512(t e 20))S0(Succ(it 512(t e 20)))))
 (maximum:derives G(fact S0(Succ(it 512(t e 20))) Maximum[Succ(a 9);a 10;level]))
 (number:derives G(fact S0(Succ(it 512(t e 20))) Natural[rank;level])):derives G(Request.result v).
Proof.
 pose(display:=LambdaAgreement.parent world asked site B bh S0 level rank fam mid maximum number).
 pose(row:=LambdaAgreement.body world asked site z u q B bh port fam).
 pose(entry:=Agreement.entry _ _ _ world).
 pose(floor:=ContextRoom.stage _ _ _ _ entry(Body.child_cap _ _ _ _ _ _ 2 ltac:(cbn;lia) world asked site)(Body.stage port)).
 assert(lift:forall i,i<=512-> le G(it i(t e 0))z)
   by(intros i H;eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact H|exact floor]).
 pose(old:=transitive _ _ _ _ (Fees.width world)(lift 0 ltac:(lia))).
 pose(tags:=transitive _ _ _ _(Fees.tag G(t e 0))(lift 128 ltac:(lia))).
 pose(dom:=SelectedNode.tag_rows site 0 _ eq_refl). pose(term:=SelectedNode.tag_rows site 1 _ eq_refl).
 pose(codom:=and_left _ _ _(Domain.ready _ _ _ _ _ _ _ _ _ _ _ fam)).
 destruct(Fees.contexts world asked guard)as [D E].
 pose(n:=CaseContext.number _ _ _ _ _(SelectedNode.premises site)).
 pose(i:=and_left _ _ _ numbers). pose(j:=and_right _ _ _ numbers).
 assert(middle:le G(it 512(t e 20))(t e 0)).
 { eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact(ltac:(lia):512<=2442)|exact(Universe.lower _ _ entry)]. }
 pose(fee:=transitive _ _ _ _ middle(lift 0 ltac:(lia))).
 pose(to_raw:=transitive _ _ _ _ middle(transitive _ _ _ _(Fees.room world asked 0 0 ltac:(lia))(Main.raw_room _ _ _ guard))).
 pose(mx:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ to_raw mid(and_left _ _ _(Write.banks asked))maximum).
 apply(Install.abstraction G e c v a b B q level z world asked site row mx).
 - intros [|[|[|[|[|[|[|[|[|[|[|[|rest]]]]]]]]]]]];cbn [FormationSites.lambda_regs nth].
   + exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 n)old).
   + exact(transitive _ _ _ _ D(lift 128 ltac:(lia))).
   + exact(transitive _ _ _ _ E(lift 128 ltac:(lia))).
   + exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 i)old).
   + exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 j)old).
   + exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 dom)tags).
   + exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 term)tags).
   + exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 codom)tags).
   + exact(Body.paid port).
   + exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 i)old).
   + exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 j)old).
   + exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 2 maximum)fee).
   + destruct rest;apply zero.
 - exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 2 term)tags).
 - eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact(ltac:(lia):256<=512)|exact(Body.room port)].
 - exact(and_left _ _ _ display).
 - exact(and_right _ _ _ display).
Qed.
End Node.
Print Assumptions post.
