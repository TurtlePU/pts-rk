(** Recover the exact declaration erasure and numeral of ctx_cons. Its
    accepted Code also gives the input scope needed by original Context. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticTermTowerBounds
 ArithmeticNaturalTotality ArithmeticNumericEnvelopes ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticSourceModelWitnesses
 ArithmeticOriginalModelExistence ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticBinaryConstructors ArithmeticCallBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptErasureLifting Require Compact Donor Numbers Rebase.
From ManuscriptProbeDepth Require DomainScope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Definition width z:=it 320 z.
Lemma room G z r (space:derives G(Le(width z)r)) k (fit:k<=320):derives G(Le(it k z)r).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone,fit|exact space]. Qed.

Definition code G V H W R U P X L z n t y (old:derives G(model W R(Succ W)))(src:derives G(TypingProgram.model V R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(six:derives G(TypingProgram.model X P(Succ U)L))
 (ur:derives G(Le(width z)U))(xr:derives G(Le(width z)X))(d:derives G(Le n z))(s:derives G(Le t z))
 (input:derives G(erases V H n t y)):derives G(erases X L n t y).
Proof.
 pose(a:=fun i=>nth i[V;H;W;R;it 2 z;U;P;X;L]Zero).
 pose(price:=Donor.width_height G (it 2 z)).
 pose(to:=fun r sp=>transitive _ _ _ _ price(room G z r sp 290 ltac:(lia))).
 pose(out:=Compact.same G a n t y (and_intro _ _ _ src(and_intro _ _ _ old(and_intro _ _ _ dst(and_intro _ _ _ six(and_intro _ _ _(to U ur)(to X xr))))))
 (ArithmeticTermTowerBounds.sum_bound _ _ _ _ d s)input).
 exact(and_left _ _ _ out).
Qed.

Lemma numeral G W R U P z c i(old:derives G(model W R(Succ W)))(dst:derives G(model U P(Succ U)))
 (ur:derives G(Le(width z)U))(v:derives G(Le i z))(num:derives G(fact R(Succ W)Natural[c;i])):
 (derives G(Le c(it 32 z))*derives G(fact P(Succ U)Natural[c;i]))%type.
Proof.
 pose(e:=Numbers.envelope _ _ _ _ _ old num).
 pose proof(ArithmeticTermTowerBounds.expression_bound(Exp(ArithmeticNumericEnvelopes.ambient(Var 0)))G(fun _=>i)z(fun _=>v))as b.
 cbn [subst_term]in b;rewrite ArithmeticNaturalTotality.ambient_subst in b.
 assert(cap:derives G(Le c(it 32 z))).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   eapply transitive;[exact e|];eapply transitive;[exact b|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]. }
 split;[exact cap|exact(Rebase.natural G (it 32 z)W R U P c i old dst(room _ _ _ ur 288 ltac:(lia))cap num)].
Qed.

Lemma scope G V H W R U P z n t y (old:derives G(model W R(Succ W)))(src:derives G(TypingProgram.model V R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(ur:derives G(Le(width z)U))(d:derives G(Le n z))(s:derives G(Le t z))
 (input:derives G(erases V H n t y)):derives G(fact P(Succ U)Scope[n;t]).
Proof.
 pose(B:=Add W(ArithmeticScopeCarrier.scope_limit V)).
 eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G B(Succ B))|].
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(K:=and_right _ _ _(here J A))end.
 pose proof(m _ old)as od;pose proof(m _ src)as sv;pose proof(m _ dst)as ds;rewrite model_rename in od,ds;rewrite model_ren in sv.
 pose proof(m _ input)as er;rewrite erases_ren in er.
 pose(bw:=m _ (ArithmeticAdditionCancellation.extend_right G W(ArithmeticScopeCarrier.scope_limit V))).
 pose proof(m _ (ArithmeticDigitBounds.extend_left G W(ArithmeticScopeCarrier.scope_limit V)))as fx;cbn [rename_formula]in fx;rewrite ArithmeticScopeCarrier.scope_limit_rename in fx.
 pose(sc:=DomainScope.scope _ _ _ _ _ _ _ sv od K bw fx _ _ _ er).
 unfold shift_formula;rewrite fact_rename.
 pose proof(Workspace.pay G(ArithmeticScopeModelRecovery.capacity(ArithmeticScopeCarrier.scope_limit(Var 0)))(fun _=>z)z ltac:(vm_compute;lia)(fun _=>reflexive _ _))as bill.
 rewrite ArithmeticScopeModelRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst in bill.
 pose proof(m _ (transitive _ _ _ _ bill(room _ _ _ ur 256 ltac:(lia))))as cap;cbn [rename_formula]in cap;rewrite ArithmeticScopeModelRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename in cap.
 exact(ArithmeticScopeModelRecovery.from_fields _ _ _ _ _ _ _ _ K ds cap sc(m _ d)(m _ s)).
Qed.
Definition guard G z n D E:=(derives G(Le n z)*derives G(Le D z)*derives G(Le E z))%type.
Lemma address G z op n D E(h:guard G z n D E)(op_ok:ArithmeticTermTowerBounds.height(invoke op[Var 0;Var 1;Var 2])<=256):
 derives G(Le(invoke op[n;D;E])(it 256 z)).
Proof. destruct h as [[d l]r];pose(v:=fun i=>nth i[n;D;E]Zero).
 pose proof(Workspace.pay G(invoke op[Var 0;Var 1;Var 2])v z op_ok
 ltac:(intros [|[|[|j]]];first[assumption|destruct j;apply zero]))as h.
 rewrite ArithmeticCallSyntax.invoke_subst in h;exact h.
Qed.
Print Assumptions code.
Print Assumptions numeral.
Print Assumptions scope.
