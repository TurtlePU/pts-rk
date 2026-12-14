(** Install rule 11 from the actual compact images. The two lifts are
    aligned by functionality before forming the dependent beta square. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds
 ArithmeticSerializationBounds ArithmeticScopeSerialization ArithmeticShiftEnvelopes ArithmeticModelCarrier
 ArithmeticShiftFunctionality ArithmeticSubstitutionConstructors ArithmeticArgumentPruning ArithmeticCallSyntax
 ArithmeticCallArguments ArithmeticShiftOutputScope.
From ManuscriptCutScope Require Board Rows Tip.
From ManuscriptFormationGraph Require RuleGraph CutAppGuards.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFundedBeta Require Sources Site Redex Visible.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation sort:=(unary TSort).
Local Ltac monotone_price ctx template base small :=
 let d:=fresh "price" in pose proof(ArithmeticTermTowerBounds.expression_bound template ctx (fun _=>base) base(fun _=>reflexive _ _)) as d;
 eapply transitive;[|exact small];eapply transitive;[exact d|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Lemma rank_image G b H Q R n k z i j
 (raw:derives G(model b H(Succ b)))(dst:derives G(model Q R(Succ Q)))(space:le G(it 256 b)Q)
 (index:le G k b)(scope:derives G(row b H Scope[n;z]))(num:derives G(row b H Natural[i;j])):
 derives G(row Q R Substitute[k;z;sort i;sort i]).
Proof.
 assert(room:le G(ArithmeticSerializationBounds.limit b)Q)by(monotone_price G (ArithmeticSerializationBounds.limit(Var 0)) b space).
 pose(code:=ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ raw dst room scope).
 pose(wide:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b)space).
 pose(number:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wide raw dst num).
 eapply (ArithmeticSubstitutionConstructors.copy G false Q R k z i j dst code number);[apply eq_reflexivity|].
 set(v:=fun i0=>nth i0[k;z;i]Zero).
 assert(fit:Workspace.small G v b).
 { intros [|[|[|h]]];unfold v;cbn[nth];first[exact index|exact(Workspace.field _ _ _ _ _ 1 scope)|exact(Workspace.field _ _ _ _ _ 0 num)|destruct h;apply zero]. }
 pose proof(Workspace.pay _ (invoke Substitute[Var 0;Var 1;sort(Var 2);sort(Var 2)])v b ltac:(vm_compute;lia)fit)as pay.
 rewrite ArithmeticCallSyntax.invoke_subst in pay;cbn[map]in pay;
 exact(transitive _ _ _ _ pay space).
Qed.
Definition install G(e w a:env)m dm H A B s u l lb
 (b:=e 7)(Q:=e 5)(R:=e 6)(k:=w 5)(z:=w 4)
 (raw:derives G(model b H(Succ b)))(dst:derives G(model Q R(Succ Q)))(fee:le G(it 256 b)Q)
 (old:derives G(RuleGraph.guard b H RuleGraph.beta a))(depth:derives G(Eq(a 2)(Succ m)))(cutoff:le G k m)
 (number:derives G(row Q R Natural[w 2;m]))(ctx:derives G(row Q R Context[m;w 3]))(next:derives G(row Q R Natural[dm;Succ m]))
 (scope:derives G(row b H Scope[m;z]))(below:derives G(row b H Scope[Succ m;lb]))
 (raise:derives G(row b H Shift[Zero;z;l]))(other:derives G(row b H Shift[Zero;z;lb]))
 (dom:derives G(row b H Substitute[k;z;a 4;A]))(fam:derives G(row b H Substitute[Succ k;lb;a 5;B]))
 (body:derives G(row b H Substitute[Succ k;l;a 6;s]))(arg:derives G(row b H Substitute[k;z;a 7;u]))
 (left:derives G(row b H Substitute[k;z;a 12;w 17]))(right:derives G(row b H Substitute[k;z;a 13;w 18]))
 (shape:derives G(Eq(w 16)(binary TApp(binary TLam A s)u))):Site.picked G true e w a m dm A B s u l.
Proof.
 pose(unique:=ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ raw other raise).
 pose(family:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)unique(eq_reflexivity _ _)(eq_reflexivity _ _)fam).
 pose(lscope:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)unique below).
 assert(sc:le G(ArithmeticScopeCarrier.scope_limit b)Q)by(monotone_price G (ArithmeticScopeCarrier.scope_limit(Var 0)) b fee).
 assert(sh:le G(ArithmeticShiftEnvelopes.limit b)Q)by(monotone_price G (ArithmeticShiftEnvelopes.limit(Var 0)) b fee).
 pose(wide:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b)fee).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G b Q H R op xs wide raw dst).
 pose(pr:=fun kk zz xx yy (i:derives G(row b H Substitute[kk;zz;xx;yy]))=>Workspace.field _ _ _ _ _ 3 i).
 destruct(Site.grades G b H a old)as [[i j] _].
 constructor.
 - assert(w153:le G(it 153 b)Q)by(eapply transitive;[|exact fee];apply ArithmeticTermTowerBounds.height_monotone;lia).
   exact(CutAppGuards.cut G true a b H Q R m k z l(w 2)(w 3)dm A B s u(w 17)(w 18)b old raw dst sc sh
    w153 depth cutoff scope raise dom family body arg left right number ctx next
    (Workspace.field _ _ _ _ _ 0 scope)(pr _ _ _ _ arg)(pr _ _ _ _ fam)(pr _ _ _ _ body)).
 - exact shape.
 - exact(copy _ _ raise).
 - exact(copy _ _ dom).
 - exact(copy _ _ family).
 - exact(copy _ _ body).
 - exact(copy _ _ arg).
 - exact(rank_image _ _ _ _ _ _ _ _ _ _ raw dst fee(Workspace.field _ _ _ _ _ 0 dom)scope i).
 - exact(rank_image _ _ _ _ _ _ _ _ _ _ raw dst fee(Workspace.field _ _ _ _ _ 0 body)lscope j).
 - intros [|[|[|[|[|[|[|t]]]]]]] hit;cbn[nth];try lia;first[exact(pr _ _ _ _ dom)|exact(pr _ _ _ _ fam)|exact(pr _ _ _ _ body)|exact(pr _ _ _ _ arg)|
   exact(pr _ _ _ _ left)|exact(pr _ _ _ _ right)|exact(Workspace.field _ _ _ _ _ 2 raise)|contradiction].
Defined.
Print Assumptions install.
