(** Physical witness prices for the four signed application clauses. The larger scratch allowance is used solely to install the rows. *)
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
From AgreementIntegration Require Import AgreementApplicationStorage.
From ManuscriptArithmeticDecoration Require Storage.
From PTSrk.SelfConsistency Require Import ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticShiftEnvelopes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation price:=Workspace.price.
Local Ltac pick h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pick r].
Local Abbreviation slots xs:=(fun i=>nth i xs Zero).
(** One physical source field pays for the application context and its outer signed constructor. *)
Definition target op p n e s t:=result(p 7)(p 4)(p 5)n e(applied op s(p 7))(applied op t(p 7)).
Lemma next_unary G b j tag x (h:derives G(funded b j x)):derives G(funded b(Succ j)(unary tag x)).
Proof. eapply ArithmeticCallEnvelope.enlarge;[apply slack,reflexive|].
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallEnvelope.next_increases|].
 apply ArithmeticPairEnvelope.pair_envelope;[apply tag_fund|exact h]. Qed.
Lemma next_binary G b j tag x y (l:derives G(funded b j x))(r:derives G(funded b j y)):
 derives G(funded b(Succ j)(binary tag x y)).
Proof. eapply ArithmeticCallEnvelope.enlarge;[apply slack,reflexive|].
 apply ArithmeticPairEnvelope.pair_envelope;[eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallEnvelope.next_increases|apply tag_fund]|].
 apply ArithmeticPairEnvelope.pair_envelope;assumption. Qed.
Lemma gap G tag e:derives G(Le(Succ(Succ e))(unary tag e)).
Proof. eapply transitive;[|exact(Storage.pair_space 2 ltac:(lia) G(atom tag)e)].
 do 2 apply ArithmeticSuccessorDeductions.successor_monotone;apply ArithmeticDigitBounds.extend_left. Qed.
Lemma paid_leaf G tag app a b (op:bool):
 derives G(funded b(unary tag a)(unary tag(if op then binary app b a else binary app a b))).
Proof. eapply widen;[apply gap|];apply next_unary;destruct op;apply next_binary;
 first[apply input_fund|apply base_fund,reflexive]. Qed.
Lemma old_bill G p e w (h:derives G(funded(p 7)e w)):derives G(funded(base p)e w).
Proof. eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticShiftEnvelopes.monotone;[apply ArithmeticAdditionOrder.right_monotone|apply reflexive]|exact h].
 eapply transitive;[apply side|apply(ArithmeticTermTowerBounds.increasing 256)]. Qed.
Local Ltac close_slots:=apply AgreementApplicationStorage.small;repeat split;first[assumption|exact tt].
Local Ltac rows:=first[assumption|apply eq_reflexivity|apply and_intro;rows].
Local Ltac store b k xs M:=
 exact(fst(EquationStorage.store _ _ _ _ _ b k (slots xs) ltac:(pick M) ltac:(close_slots) ltac:(apply one_room,M) ltac:(rows) ltac:(rows))).
Definition close_refl G p op n t (M:derives G(bank p))(T:derives G(row(p 0)(p 1)n(unary ERefl t)t t))
 (st:derives G(fact(p 2)(p 3)Scope[n;t]))(ss:derives G(scope(p 2)(p 6)n(p 7))):
 derives G(target op p n(unary ERefl t)t t).
Proof.
 pose(bn:=slot _ _ _ _ 0 T);pose(bt:=slot _ _ _ _ 2 T).
 pose (v:=slots[n;t;p 7]);assert(S:Workspace.small G v(seed p)).
 { apply AgreementApplicationStorage.small;repeat split;first[exact(input _ _ _ bn)|exact(input _ _ _ bt)|apply side|exact tt]. }
 assert(addr:derives G(Le(invoke Scope[n;applied op t(p 7)])(base p))).
 { pose(q:=invoke Scope[Var 0;applied op(Var 1)(Var 2)]).
   pose proof(Workspace.pay _ q v _ ltac:(destruct op;vm_compute;lia) S)as h;unfold q in h;
   rewrite ArithmeticCallSyntax.invoke_subst in h;cbn [map] in h;rewrite app_sub in h;exact h. }
 assert(sc:derives G(fact(p 2)(Succ(p 6)) Scope[n;applied op t(p 7)])).
 { pose(st0:=raw_scope _ _ _ M st);destruct op;eapply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode);
   first[exact st0|exact ss|eapply transitive;[exact addr|pick M]|pick M]. }
 pose proof(input_cap _ _ _ bn);pose proof(output_cap _ _ op _ bt).
 apply(put _ _ _ _ _ _ _ _ (unary ERefl(applied op t(p 7))));[exact(paid_leaf G ERefl TApp t(p 7)op)|].
 store (cap p) refl [n;applied op t(p 7)] M.
Qed.
Definition close_reduce G p op n e s t(M:derives G(bank p))(edge:derives G(fact(p 1)(Succ(p 0))Context[n;e;s;t]))
 (ss:derives G(scope(p 2)(p 6)n(p 7))):derives G(target op p n(unary EReduce e)s t).
Proof.
 apply(put _ _ _ _ _ _ _ _ (unary EReduce(applied_step op e(p 7))));[destruct op;[exact(paid_leaf G EReduce SAppRight e(p 7)true)|exact(paid_leaf G EReduce SAppLeft e(p 7)false)]|].
 apply(application_edge G (p 4)(p 2)(Succ(p 6))(p 5)n e s t(p 7)op false);[pick M|apply(copy _ _ _ _ M edge)|exact ss|].
 eapply transitive with(t:=receiver(cap p));[|pick M]. do 3 apply ArithmeticTermTowerBounds.monotone.
 eapply transitive with(t:=seed p).
 - apply ArithmeticAdditionOrder.left_monotone,ArithmeticDiscreteOrder.reflects;exact(and_left _ _ _ edge).
 - eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|].
   eapply transitive;[apply base_cap|apply(ArithmeticTermTowerBounds.increasing 256)].
Qed.
Definition close_sym G p op n e s t w (M:derives G(bank p))(old:derives G(row(p 0)(p 1)n e s t))
 (f:derives G(funded(p 7)e w))(mapped:derives G(row(p 4)(p 5)n w(applied op s(p 7))(applied op t(p 7)))):
 derives G(target op p n(unary ESym e)t s).
Proof.
 pose proof(input_cap _ _ _ (slot _ _ _ _ 0 old));pose proof(proof_cap _ _ _ _ (slot _ _ _ _ 1 old)(old_bill _ _ _ _ f)).
 pose proof(output_cap _ _ op _ (slot _ _ _ _ 2 old));pose proof(output_cap _ _ op _ (slot _ _ _ _ 3 old)).
 apply(put _ _ _ _ _ _ _ _ (unary ESym w));[apply unary_grow,f|].
 store (cap p) sym [n;w;applied op s(p 7);applied op t(p 7)] M.
Qed.
Definition close_trans G p op n e d s m t w u (M:derives G(bank p))
 (l:derives G(row(p 0)(p 1)n e s m))(r:derives G(row(p 0)(p 1)n d m t))
 (fw:derives G(funded(p 7)e w))(fu:derives G(funded(p 7)d u))
 (lw:derives G(row(p 4)(p 5)n w(applied op s(p 7))(applied op m(p 7))))
 (ru:derives G(row(p 4)(p 5)n u(applied op m(p 7))(applied op t(p 7)))):
 derives G(target op p n(binary ETrans e d)s t).
Proof.
 pose proof(input_cap _ _ _ (slot _ _ _ _ 0 l));pose proof(proof_cap _ _ _ _ (slot _ _ _ _ 1 l)(old_bill _ _ _ _ fw));
 pose proof(proof_cap _ _ _ _ (slot _ _ _ _ 1 r)(old_bill _ _ _ _ fu)).
 pose proof(output_cap _ _ op _ (slot _ _ _ _ 2 l));pose proof(output_cap _ _ op _ (slot _ _ _ _ 3 l));
 pose proof(output_cap _ _ op _ (slot _ _ _ _ 3 r)).
 apply(put _ _ _ _ _ _ _ _ (binary ETrans w u));[apply binary_grow;assumption|].
 store (cap p) trans [n;w;u;applied op s(p 7);applied op m(p 7);applied op t(p 7)] M.
Qed.
Print Assumptions paid_leaf.
