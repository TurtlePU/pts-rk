(** Generate the original raw scope and the literal Binary serialization
    certificate for the domain of an accepted six-model erasure. *)
From Stdlib Require Import List Lia.
From ManuscriptProbeDepth Require Export ScopeNodes.
From ManuscriptObservationCost Require Payment.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticScopeSerialization ArithmeticSerializationBounds
 ArithmeticSerializationSyntax ArithmeticFactTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality.
Definition task (e:env) t n y:=Imp(fact(e 1)(Succ(e 0))Code[n;t;y])(fact(e 5)(Succ(e 4))Scope[n;t]).
Definition schema (_:bool):=task(fun i=>Var(3+i))(Var 2)(Var 0)(Var 1).
Definition past_sc:=past(both 2 schema).
Lemma matrix b e t a:instance 2 schema b e t a=task e t(a 0)(a 1).
Proof. unfold instance,schema,task;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. apply bounded_imp;apply fact_bounded. Qed.
Lemma read_at G e n t y (I:derives G(at_index(both 2 schema)e t))(R:derives G(fact(e 1)(Succ(e 0))Code[n;t;y])):
 derives G(fact(e 5)(Succ(e 4))Scope[n;t]).
Proof.
 pose(a:=fun j=>nth j [n;y] Zero).
 assert(F:forall j,j<2->derives G(Le(a j)(e 0))) by(intros [|[|j]] L;[exact(Payment.within _ _ _ _ _ 0 R)|exact(Payment.within _ _ _ _ _ 2 R)|lia]).
 pose proof(BoundedWalk.read _ _ _ true _ _ _ I F) as S;rewrite matrix in S;exact(imp_elim _ _ _ S R).
Qed.
Lemma recurse G e i a root (E:In i(groups Erasure))(I:derives G(past_sc e root))
 (K:derives G(Eq(subject i a)root))(C:TypingViews.premises G(e 1)(Succ(e 0))(kids i a)):scan G e i a.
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
 eapply (ArithmeticFactTransport.transport _ _ _ Scope [Var 0;subject i Var]);
 [exact(N,(Key,tt))|].
 eapply (write _ (act f e) _ _ inc S).
 - eapply left_equality;[apply ArithmeticEquality.symmetry;exact N|exact(Payment.within _ _ _ _ _ 0 Old)].
 - eapply left_equality;[apply ArithmeticEquality.symmetry;exact Key|exact(Payment.within _ _ _ _ _ 1 Old)].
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
Hypothesis room:derives G(Le(ArithmeticScopeCarrier.scope_limit V)U).
Variables n t y:term.
Hypothesis input:derives G(fact H(Succ V)Code[n;t;y]).
Theorem scope:derives G(fact P(Succ U)Scope[n;t]).
Proof.
 set(e:=fun j=>nth j [V;H;W;R;U;P]Zero).
 assert(M:derives G(subst_formula e(frame Var))) by(rewrite frame_sub;repeat first[assumption|apply and_intro]).
 pose proof(BoundedWalk.all 2 schema(frame Var) small point _ e M) as Every.
 pose proof(all_elim _ _ t Every) as F;rewrite prop_inst in F;exact(read_at _ e _ _ _ F input).
Qed.
Variables (X Q:term).
Hypothesis final:derives G(model X Q(Succ X)).
Hypothesis funded:derives G(Le(ArithmeticSerializationBounds.limit U)X).
Theorem binary:derives G(ArithmeticSerializationSyntax.certificate X Q t).
Proof. exact(ArithmeticScopeSerialization.serialize G U P X Q n t dest final funded scope). Qed.
Theorem code:derives G(fact Q(Succ X)Code[t]).
Proof. exact(ArithmeticScopeSerialization.scope_code G U P X Q n t dest final funded scope). Qed.
End Receiver.
Print Assumptions scope.
Print Assumptions binary.
Print Assumptions code.
