(** Bounds for the fields of an equation whose proof number is held in
    an arbitrary six table.  The raw receiver pays only for the local key and depth. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTreeCodes ArithmeticTermTowerBounds ArithmeticScopeModelRecovery ArithmeticScopeCarrier
 ArithmeticSubstitutionModelRecovery ArithmeticContextInsertionSyntax ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticBinaryConstructors ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticDigitBounds.
From ManuscriptPassCertificateCost Require Pricing.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptSignedSubstitution Require Import Window.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition raw_width b:=it 153 b. Definition register_width b:=it 32 b.
Definition part G n d B (fund:derives G(Le(Add n d)B)):derives G(Le d B):=
 transitive _ _ _ _(ArithmeticDigitBounds.extend_left G n d)fund.
Definition level G n d B (fund:derives G(Le(Add n d)B)):derives G(Le n B):=
 transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right G n d)fund.
Lemma descend G n d j B (fund:derives G(Le(Add n d)B))(smaller:derives G(Le(Succ j)d)):
 derives G(Le(Add(Succ n)j)B).
Proof. eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
 eapply left_equality;[apply arithmetic,addition_successor|apply transitive with(t:=Add n d);[apply ArithmeticAdditionOrder.right_monotone,smaller|exact fund]]. Qed.
Lemma stay G n d j B (fund:derives G(Le(Add n d)B))(smaller:derives G(Le(Succ j)d)):
 derives G(Le(Add n j)B).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;apply ArithmeticCallBounds.forget_successor,smaller|exact fund]. Qed.
Lemma field G B x d (small:derives G(Le x B)):derives G(Storage.paid(Add B d)x).
Proof. apply Storage.raw;eapply transitive;[exact small|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Lemma registers G B d x (small:derives G(Le d B))(p:derives G(Storage.paid(Add B d)x)):derives G(Le x(register_width B)).
Proof. eapply transitive;[exact(Pricing.code_bound _ _ _ _ p)|].
 apply Pricing.bill;[apply reflexive|exact small]. Qed.
Lemma widen G B p q x (smaller:derives G(Le p q))(v:derives G(Storage.paid(Add B p)x)):
 derives G(Storage.paid(Add B q)x).
Proof. eapply Storage.grow;[apply ArithmeticAdditionOrder.right_monotone,smaller|exact v]. Qed.
Lemma parent G B d j x y tag (tiny:ArithmeticTreeCodes.tag_number tag<=16)
 (gap:derives G(Le(Succ j)d))(l:derives G(Storage.paid(Add B j)x))(r:derives G(Storage.paid(Add B j)y)):
 derives G(Storage.paid(Add B d)(binary tag x y)).
Proof. eapply Storage.grow;[|exact(Storage.binary_cell _ _ _ _ _ tiny l r)].
 eapply left_equality;[apply arithmetic,addition_successor|apply ArithmeticAdditionOrder.right_monotone,gap]. Qed.
Definition route W B U:=Or(Le W U)(Le(raw_width B)U).
Lemma scope G W R P B U n t (old:derives G(raw W R))(dst:derives G(raw U P))(how:derives G(route W B U))(r:derives G(sc W R n t))
 (sn:derives G(Le n B))(st:derives G(Le t B)):derives G(sc U P n t).
Proof. eapply or_elim;[exact how|eapply ArithmeticModelCarrier.original_fact;[apply here|apply under,old|apply under,dst|apply under,r]|].
 refine(ArithmeticScopeModelRecovery.from_fields _ W R U P B n t (under _ _ _ old)(under _ _ _ dst) _ (under _ _ _ r)(under _ _ _ sn)(under _ _ _ st)).
 eapply transitive with(t:=raw_width B);[apply under|apply here].
 pose proof(Window.expression G(ArithmeticScopeModelRecovery.capacity(ArithmeticScopeCarrier.scope_limit(Var 0)))
 (fun _=>B)B 153(fun _=>reflexive _ _)ltac:(vm_compute;lia))as h;rewrite ArithmeticScopeModelRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst in h;exact h. Qed.
Lemma cut G W R P B U0 n b u y (old:derives G(raw W R))(dst:derives G(raw U0 P))(how:derives G(route W B U0))
 (body:derives G(sc W R(Succ n)b))(arg:derives G(sc W R n u))(r:derives G(fact R(Succ W)Substitute[Zero;u;b;y]))
 (sn:derives G(Le n B))(sb:derives G(Le b B))(su:derives G(Le u B)):derives G(fact P(Succ U0)Substitute[Zero;u;b;y]).
Proof. eapply or_elim;[exact how|eapply ArithmeticModelCarrier.original_fact;[apply here|apply under,old|apply under,dst|apply under,r]|].
 refine(ArithmeticSubstitutionModelRecovery.recover _ W R U0 P B n Zero u b y (under _ _ _ old)(under _ _ _ dst) _ (zero _ _)(under _ _ _ body)(under _ _ _ arg)(under _ _ _ r)(under _ _ _ sn)(under _ _ _ sb)(under _ _ _ su)).
 eapply transitive with(t:=raw_width B);[apply under|apply here].
 pose proof(Window.expression G(ArithmeticSubstitutionModelRecovery.size(Var 0))(fun _=>B)B 153(fun _=>reflexive _ _)ltac:(vm_compute;lia))as h;
 rewrite ArithmeticSubstitutionModelRecovery.size_subst in h;exact h. Qed.
Lemma redex G W d A b u (gap:derives G(Le(ArithmeticTreeCodes.numeral 2)d))(ra:derives G(Le A W))(rb:derives G(Le b W))(ru:derives G(Le u W)):
 derives G(Storage.paid(Add W d)(binary TApp(binary TLam A b)u)).
Proof. eapply Storage.grow with(x:=Succ(Succ W)).
 - eapply left_equality with(s:=Add W(ArithmeticTreeCodes.numeral 2));[|apply ArithmeticAdditionOrder.right_monotone,gap].
   eapply transitivity;[apply arithmetic,addition_successor|apply successor].
   eapply transitivity;[apply arithmetic,addition_successor|apply successor,arithmetic,addition_zero].
 - apply Storage.binary_cell;[cbn;lia|apply Storage.binary_cell;[cbn;lia|apply Storage.raw,ra|apply Storage.raw,rb]|
   eapply Storage.grow;[apply successor_right,reflexive|apply Storage.raw,ru]].
Qed.
