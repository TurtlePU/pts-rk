(** Recover scope of the output of every physical erasure. DomainScope
    handles the input of Code. This induction handles its Church output,
    including the erase_var guard and both original shifts of erase_pi. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptProbeDepth Require Import DomainScope.
From ManuscriptObservationCost Require Payment.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticEquations Require Import AgreementScope.
From ManuscriptErasureScope Require Import Templates.
From PTSrk.SelfConsistency Require Import ArithmeticShiftScope ArithmeticCallSyntax ArithmeticContextInsertionSyntax
 ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticFactTransport ArithmeticModelCarrier ArithmeticScopeConstructors ArithmeticBinaryConstructors ArithmeticSuccessorDeductions ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Definition frame(e:env):=And(TypingProgram.model(e 0)(e 3)(Succ(e 2))(e 1))
 (And(model(e 2)(e 3)(Succ(e 2)))(And(model(e 4)(e 5)(Succ(e 4)))
 (And(Le(e 2)(e 4))(And(Le(Workspace.price(e 0))(e 4))(Le(scope_width 5)(e 4)))))).
Lemma frame_sub e:subst_formula e(frame Var)=frame e.
Proof. unfold frame,TypingProgram.model,model;cbn [subst_formula];rewrite !ArithmeticLeastModelSubstitution.least_subst,
 !ArithmeticHornModelSubstitution.relative_operator_subst,!ArithmeticHornModelSubstitution.original_operator_subst;
 cbn [subst_term];unfold scope_width,Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_subst,ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma frame_ren e f:rename_formula f(frame e)=frame(act f e).
Proof. rewrite <-(frame_sub e),ArithmeticFormulaActions.rename_subst_formula,frame_sub;reflexivity. Qed.
Local Opaque scope_width.
Definition value i a:=nth 2(snd(output i a))Zero.
Definition scoped G e i a:=forall j n t y,nth_error(kids i a)j=Some(Code,[n;t;y])->derives G(fact(e 5)(Succ(e 4))Scope[n;y]).
Definition local_env i a j:=if j <? regs i then a j else Zero.
Local Ltac cost:=vm_compute;lia.
Lemma write G e i a (E:In i(groups Erasure))(M:derives G(frame e))
 (B:forall j,j<regs i->derives G(Le(a j)(e 0)))(O:premises G(e 3)(Succ(e 2))(ext i a))(guard:derives G(guard i a))
 (C:scoped G e i a):derives G(fact(e 5)(Succ(e 4))Scope[a 0;value i a]).
Proof.
 pose(p:=local_env i a).
 assert(raw:derives G(model(e 4)(e 5)(Succ(e 4)))) by(take M).
 assert(alloc:derives G(Le(Workspace.price(e 0))(e 4))) by(take M).
 assert(bounds:Workspace.small G p(e 0)).
 { intro j;unfold p,local_env;destruct(j <? regs i)eqn:l;[apply B,Nat.ltb_lt,l|apply zero]. }
 assert(num:forall j x v,nth_error(ext i a)j=Some(Natural,[x;v])->derives G(fact(e 5)(Succ(e 4))Natural[x;v])).
 { intros j x v row;eapply ArithmeticModelCarrier.original_fact;[take M|take M|exact raw|exact(O j _ _ row)]. }
 assert(num0:forall j,code_size(encode_nat j)<=5->derives G(natrow(e 5)(e 4)j))
 by(intros j fit;apply(natural_row G 5 _ _ raw ltac:(exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M)))))) j fit)).
 pose(addr:=Templates.head G (e 4)(e 0)p bounds alloc).
 assert(appnode:forall k s t,ArithmeticTermTowerBounds.height(invoke Scope[k;ap s t])<=256->
 derives G(scope_at(e 4)(e 5)p k s)->derives G(scope_at(e 4)(e 5)p k t)->derives G(scope_at(e 4)(e 5)p k(ap s t))).
 { intros k s t h l r;pose(d:=addr _ _ h);unfold scope_at,ap in d|-*;rewrite ArithmeticContextInsertionSyntax.binary_subst in d|-*.
   exact(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode _ _ _ _ _ raw l r d). }
 Ltac digit src lit:=first[exact(src 0 _ _ eq_refl)|exact(src 1 _ _ eq_refl)|exact(src 2 _ _ eq_refl)|exact(src 3 _ _ eq_refl)|
 match goal with |-derives _ (fact _ _ Natural [subst_term _ (nc ?j);_])=>
 unfold nc;rewrite subst_lit;exact(lit j ltac:(vm_compute;lia)) end].
 Ltac build_scope g r sz room ap0 orig lit guard0 cs:=
 first[assumption|exact(cs 0 _ _ _ eq_refl)|exact(cs 1 _ _ _ eq_refl)|
 apply(sc_lam _ _ _ _ _ r sz room);[cost|build_scope g r sz room ap0 orig lit guard0 cs|build_scope g r sz room ap0 orig lit guard0 cs]|
 apply ap0;[cost|build_scope g r sz room ap0 orig lit guard0 cs|build_scope g r sz room ap0 orig lit guard0 cs]|
 eapply(sc_leaf _ _ _ _ _ r sz room _ false);[cost|digit orig lit|apply eq_reflexivity]|
 eapply(sc_leaf _ _ _ _ _ r sz room _ true);[cost|digit orig lit|first[exact guard0|repeat apply ArithmeticSuccessorDeductions.successor_monotone;apply zero]]].
 destruct i;[| | | | |exfalso;cbn [groups In] in E;intuition discriminate].
 - change (derives G(scope_at(e 4)(e 5)p(Var 0)(universe(Var 3)))).
   build_scope G raw bounds alloc appnode num num0 guard C.
 - change (derives G(scope_at(e 4)(e 5)p(Var 0)(var(Var 1)))).
   build_scope G raw bounds alloc appnode num num0 guard C.
 - assert(Y:derives G(scope_at(e 4)(e 5)p(Var 0)(lam dummy(Var 10))))by(build_scope G raw bounds alloc appnode num num0 guard C).
   assert(get:forall j x y,nth_error(ext PiNode a)j=Some(Shift,[Zero;x;y])->derives G(fact(e 5)(Succ(e 4))Shift[Zero;x;y])).
   { intros j x y h;eapply ArithmeticModelCarrier.original_fact;[take M|take M|exact raw|exact(O j _ _ h)]. }
   pose(sx:=ArithmeticShiftScope.scope_shift G (e 4)(e 5)(a 0)Zero _ _ raw (C 0 _ _ _ eq_refl)(get 4 _ _ eq_refl)(addr (Succ(Var 0))(Var 11)ltac:(cost))).
   pose(sy:=ArithmeticShiftScope.scope_shift G (e 4)(e 5)(a 0)Zero _ _ raw Y (get 5 _ _ eq_refl)(addr (Succ(Var 0))(Var 12)ltac:(cost))).
   change (derives G(scope_at(e 4)(e 5)p(Var 0)(pi_code(Var 7)(Var 8)(Var 11)(Var 12)))).
   build_scope G raw bounds alloc appnode num num0 guard C.
 - change (derives G(scope_at(e 4)(e 5)p(Var 0)(lam dummy(Var 4)))).
   build_scope G raw bounds alloc appnode num num0 guard C.
 - change (derives G(scope_at(e 4)(e 5)p(Var 0)(ap(Var 3)(Var 4)))).
   build_scope G raw bounds alloc appnode num num0 guard C.
Qed.
Definition task (e:env) t n y:=Imp(fact(e 1)(Succ(e 0))Code[n;t;y])(fact(e 5)(Succ(e 4))Scope[n;y]).
Definition schema (_:bool):=task(fun i=>Var(3+i))(Var 2)(Var 0)(Var 1).
Definition past_sc:=past(both 2 schema).
Lemma matrix b e t a:instance 2 schema b e t a=task e t(a 0)(a 1).
Proof. unfold instance,schema,task;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. apply bounded_imp;apply fact_bounded. Qed.
Lemma read_at G e n t y (I:derives G(at_index(both 2 schema)e t))(R:derives G(fact(e 1)(Succ(e 0))Code[n;t;y])):
 derives G(fact(e 5)(Succ(e 4))Scope[n;y]).
Proof.
 pose(a:=fun j=>nth j [n;y] Zero).
 assert(F:forall j,j<2->derives G(Le(a j)(e 0))) by(intros [|[|j]] L;[exact(Payment.within _ _ _ _ _ 0 R)|exact(Payment.within _ _ _ _ _ 2 R)|lia]).
 pose proof(BoundedWalk.read _ _ _ true _ _ _ I F) as S;rewrite matrix in S;exact(imp_elim _ _ _ S R).
Qed.
Lemma recurse G e i a root (E:In i(groups Erasure))(I:derives G(past_sc e root))
 (K:derives G(Eq(subject i a)root))(C:TypingViews.premises G(e 1)(Succ(e 0))(kids i a)):scoped G e i a.
Proof.
 intros j n t y hit;pose proof(C _ _ _ hit) as Row.
 assert(L:derives G(Le(Succ t)(subject i a))).
 { destruct i;try solve[exfalso;cbn [groups In] in E;intuition discriminate];
   destruct j as [|[|j]];try discriminate;try (destruct j;discriminate);
   inversion hit;subst;first[apply bin_left|apply bin_right|apply domain]. }
 pose proof(ArithmeticPrefixRules.use_row _ _ _ _ I (right_equality _ _ _ _ K L)) as P;rewrite prop_inst in P.
 exact(read_at _ _ _ _ _ P Row).
Qed.
Lemma point G e t b (M:derives G(subst_formula e(frame Var)))(I:derives G(past_sc e t)):
 derives G(instance 2 schema b e t Var).
Proof.
 rewrite frame_sub in M;rewrite matrix;apply imp_intro.
 match goal with |-derives (?A::G) _=>pose proof(here G A) as Row;pose proof(under _ A _ M) as Model;pose proof(under _ A _ I) as Past end.
 eapply(DepthView.inspect _ (e 0)(e 3)(Succ(e 2))(e 1)Erasure _ _ ltac:(take Model) Row).
 intros i inc J f move B F kids ext guard.
 pose proof(move _ Row) as Old;rewrite fact_rename in Old|-*;cbn [map rename_term] in Old|-*.
 pose proof(move _ Model) as S;rewrite frame_ren in S.
 pose proof(move _ Past) as P;unfold past_sc in P;rewrite past_ren in P.
 pose proof(F 0) as N;rewrite pieces in N;cbn [nth] in N.
 pose proof(F 1) as Key.
 eapply (ArithmeticFactTransport.transport _ _ _ Scope [Var 0;value i Var]);
 [exact(N,(F 2,tt))|].
 eapply (write _ (act f e) _ _ inc S).
 - exact B.
 - exact ext.
 - exact guard.
 - eapply recurse;[exact inc|exact P|exact Key|exact kids].
Qed.
Section Receiver.
Variables (G:list formula)(V H W R U P:term).
Hypothesis src:derives G(TypingProgram.model V R(Succ W)H).
Hypothesis raw:derives G(model W R(Succ W)).
Hypothesis dest:derives G(model U P(Succ U)).
Hypothesis include_raw:derives G(Le W U).
Hypothesis room:derives G(Le(Workspace.price V)U).
Hypothesis digits:derives G(Le(scope_width 5)U).
Variables n t y:term.
Hypothesis input:derives G(fact H(Succ V)Code[n;t;y]).
Theorem scope:derives G(fact P(Succ U)Scope[n;y]).
Proof.
 set(e:=fun j=>nth j [V;H;W;R;U;P]Zero).
 assert(M:derives G(subst_formula e(frame Var))) by(rewrite frame_sub;repeat first[assumption|apply and_intro]).
 pose proof(BoundedWalk.all 2 schema(frame Var) small point _ e M) as Every.
 pose proof(all_elim _ _ t Every) as F;rewrite prop_inst in F;exact(read_at _ e _ _ _ F input).
Qed.
End Receiver.
Print Assumptions scope.
