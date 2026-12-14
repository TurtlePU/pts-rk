From ManuscriptFundedWeakLookup Require Export State.
From ManuscriptArithmeticPass Require Export Workspace.
From PTSrk.SelfConsistency Require Export ArithmeticSerializationBounds ArithmeticTermTowerBounds
 ArithmeticOffsetShiftProgram ArithmeticCallArguments ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R := (fact R(Succ W)).
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ready:=ArithmeticOffsetLookupOperations.ready.
Definition config(e p:env):env:=fun j=>match j with 1=>p 0|5=>p 2|6=>p 3|_=>e j end.
Definition funds e p:=And(ready(State.P p)(p 0)(p 1)(p 2)(p 3))
 (And(model(p 4)(p 5)(Succ(p 4)))(And(Le(ArithmeticSerializationBounds.limit(p 4))(p 2))
 (And(Le(it ArithmeticOffsetLookupBudget.height(p 4))(p 2))(And(Le(Bank.images(p 0))(p 4))
 (And(Le(e 1)(p 0))(And(Le(p 7)(p 0))(And(row(p 0)(p 1)Context[p 6;p 8])
 (Actions.physical(config e p))))))))).
Lemma funds_ren e p f:rename_formula f(funds e p)=funds(mapped(rn f)e)(mapped(rn f)p).
Proof. unfold funds;cbn [rename_formula];rewrite ArithmeticOffsetLookupOperations.ready_rename,model_rename,
 ArithmeticSerializationBounds.limit_rename,ArithmeticTermTowerBounds.iterate_rename,Allocate.images_ren,
 fact_rename,Hidden.physical_ren.
 change(ArithmeticOffsetSubstitutionSetup.rename_parameters f(State.P p)) with
 (ArithmeticOffsetSubstitutionSetup.rename_parameters f(Actions.small(config e p)(State.aux p))).
 rewrite Hidden.bank_ren;reflexivity. Qed.
Definition given:=Tape.Assumptions funds funds_ren.
Ltac component h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in component r].
Section At.
Context G (e p:env)(fund:derives G(funds e p)).
Definition lookup_ready:=and_left _ _ _ fund.
Definition bank:=ArithmeticOffsetLookupOperations.setup _ _ _ _ _ _ lookup_ready.
Definition src:=ArithmeticOffsetLookupOperations.source_model _ _ _ _ _ _ lookup_ready.
Definition dst:=ArithmeticOffsetLookupOperations.target_model _ _ _ _ _ _ lookup_ready.
Definition compact:derives G(model(p 4)(p 5)(Succ(p 4))). Proof. component fund. Qed.
Definition source_in:derives G(Le(p 0)(Bank.source(p 0))):=ArithmeticScopeCarrier.carrier_bound _ _ _ (reflexive _ _).
Definition within G0 E A (eb:derives G0(Le E(p 4)))(ab:derives G0(Le A(p 4)))
 (base:derives G0(funds e p)):derives G0(Le(ArithmeticOffsetLookupOperations.head_limit(State.P p)(p 0)E A)(p 2)).
Proof.
 pose(b:=ArithmeticOffsetLookupOperations.setup _ _ _ _ _ _(and_left _ _ _ base)).
 pose(c:=ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ b).
 assert(o:derives G0(Le(Bank.images(p 0))(p 4)))by component base.
 pose(s:=transitive _ _ _ _ c o).
 eapply transitive;[exact(ArithmeticOffsetLookupBudget.dominates G0(State.P p)(p 0)(p 4)E A eb ab)|].
 eapply transitive;[apply ArithmeticOffsetLookupBudget.bound;[|exact s|exact o|apply reflexive]|component base].
 eapply transitive;[apply ArithmeticScopeCarrier.carrier_bound,reflexive|exact s].
Qed.
End At.
Lemma depth_eq G W R n m D (eq:derives G(Eq n m))(ctx:derives G(row W R Context[n;D])):
 derives G(row W R Context[m;D]).
Proof. eapply two_equal;[exact eq|apply eq_reflexivity|exact ctx]. Qed.
Lemma children G W R a i D A (M:derives G(model W R(Succ W)))
 (ctx:derives G(row W R Context[Add a(Succ i);binary GExtend D A])):
 derives G(And(row W R Context[Add a i;D])(row W R Scope[Add a i;A])).
Proof. apply ArithmeticContextSuccessorView.children;[exact M|eapply depth_eq;[apply arithmetic,addition_successor|exact ctx]]. Qed.
