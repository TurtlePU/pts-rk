(** Exact-key forms of the storage constructors from AgreementApplicationStorage. *)
From AgreementIntegration Require Import AgreementApplicationStorage.
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticTermTowerBounds
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticScopeConstructors
 ArithmeticBinaryConstructors ArithmeticPositiveMonotonicity.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticEquations Require Import EquationProgram EquationRows.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require EquationStorage.
From AgreementIntegration Require Import AgreementApplicationBudget AgreementApplicationResult AgreementSelectorStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Import AgreementApplicationStorage.
Local Abbreviation price:=Workspace.price.
Local Ltac pick h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pick r].
Local Abbreviation slots xs:=(fun i=>nth i xs Zero).
Local Fixpoint bounds G b (xs:list term):Type:=match xs with []=>unit|x::ys=>(derives G(Le x b)*bounds G b ys)%type end.
Local Lemma small G b xs:bounds G b xs->Workspace.small G(slots xs)b.
Proof. induction xs as [|x xs ih];intros H [|i];cbn [nth];try apply zero;[exact(fst H)|apply(ih(snd H))]. Qed.
Local Ltac close_slots:=apply small;repeat split;first[assumption|exact tt].
Local Ltac rows:=first[assumption|apply eq_reflexivity|apply and_intro;rows].
Local Ltac store b k xs M:=
 exact(fst(EquationStorage.store _ _ _ _ _ b k (slots xs) ltac:(pick M) ltac:(close_slots) ltac:(apply one_room,M) ltac:(rows) ltac:(rows))).
Lemma close_refl G p op n t (M:derives G(bank p))(T:derives G(row(p 0)(p 1)n(unary ERefl t)t t))
 (st:derives G(fact(p 2)(p 3)Scope[n;t]))(ss:derives G(scope(p 2)(p 6)n(p 7))):
 (derives G(funded(base p)(unary ERefl t)(unary ERefl(applied op t(p 7)))) * derives G(row(p 4)(p 5)n(unary ERefl(applied op t(p 7)))(applied op t(p 7))(applied op t(p 7))))%type.
Proof.
 pose(bn:=slot _ _ _ _ 0 T);pose(bt:=slot _ _ _ _ 2 T).
 pose (v:=slots[n;t;p 7]);assert(S:Workspace.small G v(seed p)).
 { apply small;repeat split;first[exact(input _ _ _ bn)|exact(input _ _ _ bt)|apply side|exact tt]. }
 assert(cost:derives G(Le(unary ERefl(applied op t(p 7)))(base p))).
 { pose (q:=unary ERefl(applied op(Var 1)(Var 2))).
   pose proof(Workspace.pay _ q v _ ltac:(destruct op;vm_compute;lia) S)as h;unfold q in h;
   rewrite ArithmeticTypedVariable.unary_subst,app_sub in h;exact h. }
 assert(addr:derives G(Le(invoke Scope[n;applied op t(p 7)])(base p))).
 { pose(q:=invoke Scope[Var 0;applied op(Var 1)(Var 2)]).
   pose proof(Workspace.pay _ q v _ ltac:(destruct op;vm_compute;lia) S)as h;unfold q in h;
   rewrite ArithmeticCallSyntax.invoke_subst in h;cbn [map] in h;rewrite app_sub in h;exact h. }
 assert(sc:derives G(fact(p 2)(Succ(p 6)) Scope[n;applied op t(p 7)])).
 { pose(st0:=raw_scope _ _ _ M st);destruct op;eapply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode);
   first[exact st0|exact ss|eapply transitive;[exact addr|pick M]|pick M]. }
 pose proof(input_cap _ _ _ bn);pose proof(output_cap _ _ op _ bt).
 split;[apply base_fund,cost|].
 store (cap p) refl [n;applied op t(p 7)] M.
Qed.
Lemma close_reduce G p op n e s t(M:derives G(bank p))(edge:derives G(fact(p 1)(Succ(p 0))Context[n;e;s;t]))
 (ss:derives G(scope(p 2)(p 6)n(p 7))):(derives G(funded(base p)(unary EReduce e)(unary EReduce(applied_step op e(p 7)))) * derives G(row(p 4)(p 5)n(unary EReduce(applied_step op e(p 7)))(applied op s(p 7))(applied op t(p 7))))%type.
Proof.
 pose(be:=slot _ _ _ _ 1 edge);pose(v:=slots[e;p 7]);assert(S:Workspace.small G v(seed p)).
 { apply small;repeat split;first[exact(input _ _ _ be)|apply side|exact tt]. }
 assert(cost:derives G(Le(unary EReduce(applied_step op e(p 7)))(base p))).
 { pose(q:=unary EReduce(applied_step op(Var 0)(Var 1))).
   pose proof(Workspace.pay _ q v _ ltac:(destruct op;vm_compute;lia) S)as h.
   destruct op;unfold q,applied_step in h;rewrite ArithmeticTypedVariable.unary_subst,ArithmeticContextInsertionSyntax.binary_subst in h;exact h. }
 split;[apply base_fund,cost|].
 apply(application_edge G (p 4)(p 2)(Succ(p 6))(p 5)n e s t(p 7)op false);[pick M|apply(copy _ _ _ _ M edge)|exact ss|].
 eapply transitive with(t:=receiver(cap p));[|pick M]. do 3 apply ArithmeticTermTowerBounds.monotone.
 eapply transitive with(t:=seed p).
 - apply ArithmeticAdditionOrder.left_monotone,ArithmeticDiscreteOrder.reflects;exact(and_left _ _ _ edge).
 - eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|].
   eapply transitive;[apply base_cap|apply(ArithmeticTermTowerBounds.increasing 256)].
Qed.
Lemma close_sym G p op n e s t w (M:derives G(bank p))(old:derives G(row(p 0)(p 1)n e s t))
 (f:derives G(funded(base p)e w))(mapped:derives G(row(p 4)(p 5)n w(applied op s(p 7))(applied op t(p 7)))):
 (derives G(funded(base p)(unary ESym e)(unary ESym w)) * derives G(row(p 4)(p 5)n(unary ESym w)(applied op t(p 7))(applied op s(p 7))))%type.
Proof.
 pose proof(input_cap _ _ _ (slot _ _ _ _ 0 old));pose proof(proof_cap _ _ _ _ (slot _ _ _ _ 1 old)f).
 pose proof(output_cap _ _ op _ (slot _ _ _ _ 2 old));pose proof(output_cap _ _ op _ (slot _ _ _ _ 3 old)).
 split;[apply unary_grow,f|].
 store (cap p) sym [n;w;applied op s(p 7);applied op t(p 7)] M.
Qed.
Lemma close_trans G p op n e d s m t w u (M:derives G(bank p))
 (l:derives G(row(p 0)(p 1)n e s m))(r:derives G(row(p 0)(p 1)n d m t))
 (fw:derives G(funded(base p)e w))(fu:derives G(funded(base p)d u))
 (lw:derives G(row(p 4)(p 5)n w(applied op s(p 7))(applied op m(p 7))))
 (ru:derives G(row(p 4)(p 5)n u(applied op m(p 7))(applied op t(p 7)))):
 (derives G(funded(base p)(binary ETrans e d)(binary ETrans w u)) * derives G(row(p 4)(p 5)n(binary ETrans w u)(applied op s(p 7))(applied op t(p 7))))%type.
Proof.
 pose proof(input_cap _ _ _ (slot _ _ _ _ 0 l));pose proof(proof_cap _ _ _ _ (slot _ _ _ _ 1 l)fw);
 pose proof(proof_cap _ _ _ _ (slot _ _ _ _ 1 r)fu).
 pose proof(output_cap _ _ op _ (slot _ _ _ _ 2 l));pose proof(output_cap _ _ op _ (slot _ _ _ _ 3 l));
 pose proof(output_cap _ _ op _ (slot _ _ _ _ 3 r)).
 split;[apply binary_grow;assumption|].
 store (cap p) trans [n;w;u;applied op s(p 7);applied op m(p 7);applied op t(p 7)] M.
Qed.
