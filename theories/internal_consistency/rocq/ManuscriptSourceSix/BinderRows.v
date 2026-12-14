(** Graft an equality under the right child of a genuine lambda. The
    external scope of its annotation is at the predecessor depth. *)
From ManuscriptSourceSix Require Export SignedApplication.
From AgreementIntegration Require Import AgreementApplicationBudget AgreementApplicationResult AgreementApplicationStorage.
From ManuscriptArithmeticEquations Require Import EquationProgram.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation lam:= (binary TLam). Local Abbreviation regs:=SignedRows.regs.
Local Abbreviation cap:=AgreementApplicationResult.cap. Local Abbreviation base:=AgreementApplicationResult.base.
Definition receiver_bank (p:nat->term):=And(bank p)(scope(p 2)(p 6)(p 8)(p 7)).
Definition output (p:nat->term) e s t:=result(base p)(p 4)(p 5)(p 8)e(lam(p 7)s)(lam(p 7)t).
Definition depth_bound G n d B (same:derives G(Eq d(Succ n)))(bound:derives G(Le d B)):derives G(Le n B).
Proof. apply ArithmeticCallBounds.forget_successor.
 eapply left_equality;[exact same|exact bound]. Qed.
Local Ltac from_bank H:=first[exact H|exact(and_left _ _ _ H)|let more:=constr:(and_right _ _ _ H)in from_bank more].
Lemma lambda_bound G p s (r:derives G(Le s(p 0))):derives G(Le(lam(p 7)s)(cap p)).
Proof.
 eapply transitive;[|apply base_cap]. pose(v:=regs[p 7;s]).
 change(derives G(Le(subst_term v(lam(Var 0)(Var 1)))(base p))).
 apply Workspace.pay;[vm_compute;lia|].
 intros [|[|i]];first[apply side|apply input,r|destruct i;apply zero].
Qed.
Local Ltac small_regs:=intros j;unfold regs,SignedRows.regs;repeat(destruct j as [|j];[cbn[nth];assumption|]);destruct j;apply zero.
Local Ltac child_rows:=first[assumption|apply eq_reflexivity|apply and_intro;child_rows].
Local Ltac store p k xs M:=apply(fst(EquationStorage.store _ (p 4)(p 2)(Succ(p 6))(p 5)(cap p) k(regs xs)
 ltac:(from_bank M) ltac:(small_regs) ltac:(apply one_room;exact M) ltac:(child_rows) ltac:(child_rows))).
Lemma reflexive_body G p n t (resources:derives G(receiver_bank p))(same:derives G(Eq n(Succ(p 8))))
 (old:derives G(row(p 0)(p 1)n(unary ERefl t)t t))(body:derives G(fact(p 2)(p 3)Scope[n;t])):
 derives G(output p(unary ERefl t)t t).
Proof.
 pose(M:=and_left _ _ _ resources);pose(A:=and_right _ _ _ resources).
 pose(bt:=slot _ _ _ _ 2 old);pose(bn:=depth_bound _ _ _ _ same(slot _ _ _ _ 0 old)).
 pose(v:=regs[p 8;p 7;t]);assert(S:Workspace.small G v(seed p)).
 { intros [|[|[|i]]];first[exact(input _ _ _ bn)|apply side|exact(input _ _ _ bt)|destruct i;apply zero]. }
 assert(addr:derives G(Le(invoke Scope[p 8;lam(p 7)t])(base p))).
 { change(derives G(Le(subst_term v(invoke Scope[Var 0;lam(Var 1)(Var 2)]))(base p))).
   apply Workspace.pay;[vm_compute;lia|exact S]. }
 assert(sc:derives G(scope(p 2)(p 6)(p 8)(lam(p 7)t))).
 { eapply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.LamNode);[from_bank M|exact A| |].
   - eapply two_equal;[exact same|apply eq_reflexivity|exact(raw_scope _ _ _ M body)].
   - eapply transitive;[exact addr|from_bank M]. }
 apply(put _ _ _ _ _ _ _ _ (unary ERefl(lam(p 7)t))).
 - apply base_fund;change(derives G(Le(subst_term v(unary ERefl(lam(Var 1)(Var 2))))(base p))).
   apply Workspace.pay;[vm_compute;lia|exact S].
 - pose proof(input_cap _ _ _ bn);pose proof(lambda_bound _ _ _ bt);store p refl [p 8;lam(p 7)t] M.
Qed.
Lemma reduction_body G p n e s t (resources:derives G(receiver_bank p))(same:derives G(Eq n(Succ(p 8))))
 (old:derives G(fact(p 1)(Succ(p 0))Context[n;e;s;t])):derives G(output p(unary EReduce e)s t).
Proof.
 pose(M:=and_left _ _ _ resources);pose(A:=and_right _ _ _ resources).
 pose(be:=slot _ _ _ _ 1 old);pose(bs:=slot _ _ _ _ 2 old);pose(bt:=slot _ _ _ _ 3 old);
 pose(bn:=depth_bound _ _ _ _ same(slot _ _ _ _ 0 old)).
 pose(v:=regs[p 7;e]);assert(S:Workspace.small G v(seed p)).
 { intros [|[|i]];first[apply side|exact(input _ _ _ be)|destruct i;apply zero]. }
 pose(ticket:=binary SLamRight(p 7)e).
 assert(step_bound:derives G(Le ticket(base p))).
 { change(derives G(Le(subst_term v(binary SLamRight(Var 0)(Var 1)))(base p)));apply Workspace.pay;[vm_compute;lia|exact S]. }
 assert(edge:derives G(fact(p 5)(Succ(p 4))Context[Succ(p 8);e;s;t])).
 { eapply ArithmeticCallArguments.four_equal;[exact same|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact(copy _ _ _ _ M old)]. }
 pose proof(input_cap _ _ _ bn);pose proof(input_cap _ _ _ be);pose proof(input_cap _ _ _ bs);pose proof(input_cap _ _ _ bt).
 assert(side_size:derives G(Le(p 7)(cap p))).
 { eapply transitive;[apply side|eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|apply base_cap]]. }
 assert(step:derives G(fact(p 5)(Succ(p 4))Context[p 8;ticket;lam(p 7)s;lam(p 7)t])).
 { store p (right lambda) [p 8;p 7;e;s;t] M. }
 apply(put _ _ _ _ _ _ _ _ (unary EReduce ticket)).
 - apply base_fund;change(derives G(Le(subst_term v(unary EReduce(binary SLamRight(Var 0)(Var 1))))(base p))).
   apply Workspace.pay;[vm_compute;lia|exact S].
 - pose proof(transitive _ _ _ _ step_bound(base_cap _ p));pose proof(lambda_bound _ _ _ bs);pose proof(lambda_bound _ _ _ bt).
   store p reduce [p 8;ticket;lam(p 7)s;lam(p 7)t] M.
Qed.
Lemma reverse_body G p n e s t w (M:derives G(bank p))(same:derives G(Eq n(Succ(p 8))))
 (old:derives G(row(p 0)(p 1)n e s t))(fund:derives G(funded(base p)e w))
 (mapped:derives G(row(p 4)(p 5)(p 8)w(lam(p 7)s)(lam(p 7)t))):derives G(output p(unary ESym e)t s).
Proof.
 pose proof(input_cap _ _ _ (depth_bound _ _ _ _ same(slot _ _ _ _ 0 old)));
 pose proof(proof_cap _ _ _ _ (slot _ _ _ _ 1 old) fund);
 pose proof(lambda_bound _ _ _ (slot _ _ _ _ 2 old));pose proof(lambda_bound _ _ _ (slot _ _ _ _ 3 old)).
 apply(put _ _ _ _ _ _ _ _ (unary ESym w));[apply unary_grow,fund|store p sym [p 8;w;lam(p 7)s;lam(p 7)t] M].
Qed.
Lemma join_body G p n e d s u t w v (M:derives G(bank p))(same:derives G(Eq n(Succ(p 8))))
 (L:derives G(row(p 0)(p 1)n e s u))(H:derives G(row(p 0)(p 1)n d u t))
 (fw:derives G(funded(base p)e w))(fv:derives G(funded(base p)d v))
 (lw:derives G(row(p 4)(p 5)(p 8)w(lam(p 7)s)(lam(p 7)u)))
 (rv:derives G(row(p 4)(p 5)(p 8)v(lam(p 7)u)(lam(p 7)t))):derives G(output p(binary ETrans e d)s t).
Proof.
 pose proof(input_cap _ _ _ (depth_bound _ _ _ _ same(slot _ _ _ _ 0 L)));
 pose proof(proof_cap _ _ _ _ (slot _ _ _ _ 1 L) fw);pose proof(proof_cap _ _ _ _ (slot _ _ _ _ 1 H) fv);
 pose proof(lambda_bound _ _ _ (slot _ _ _ _ 2 L));pose proof(lambda_bound _ _ _ (slot _ _ _ _ 3 L));
 pose proof(lambda_bound _ _ _ (slot _ _ _ _ 3 H)).
 apply(put _ _ _ _ _ _ _ _ (binary ETrans w v));[apply binary_grow;assumption|store p trans [p 8;w;v;lam(p 7)s;lam(p 7)u;lam(p 7)t] M].
Qed.
Print Assumptions reflexive_body.
Print Assumptions reduction_body.
Print Assumptions join_body.
