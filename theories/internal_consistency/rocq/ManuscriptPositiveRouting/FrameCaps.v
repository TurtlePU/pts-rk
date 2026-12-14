(** Normalize a loose head bound to the raw width and expose the exact child caps. *)
From Stdlib Require Import List Lia.
From ManuscriptPositiveDescent Require Import Nodes Fire.
From ManuscriptDegreeDescent Require Import DegreeCaps Rehead StayedLambda.
From ManuscriptPassLabels Require Import CertificateLabels.
From ManuscriptArithmeticTyping Require Import GradeInduction TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticMaximumFunctionality ArithmeticCallBounds
 ArithmeticSourceModelWitnesses ArithmeticCallSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Lemma loose G W R V C s h old k (md:derives G(ready V C W R k))
 (S:derives G(Le s W))(M:derives G(Le h W))(H:derives G(cap V C s h old k)):derives G(cap V C s h W k).
Proof.
 pose(caps:=and_left _ _ _ md);pose(room:=Fire.pay _ _ _ _ _ _ _ _ _ md S M(reflexive _ _));clearbody caps room;clear md.
 eapply(DegreeCaps.inspect_locals _ _ _ _ _ _ _ _ _ _ caps H);intros i J f a mv B F guard rec orig.
 pose proof(mv _ caps)as md;unfold table in md;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename in md.
 pose proof(mv _ room)as price;cbn [rename_formula] in price;rewrite ArithmeticCallSyntax.invoke_rename in price.
 pose proof(F 3)as peak;rewrite entry in peak.
 assert(eqcall:derives J(Eq(invoke Tree(fields i(replace_head(rn f W)a)))(invoke Tree(map(rn f)[s;h;W;k])))).
 { apply ArithmeticFactTransport.call_equal;rewrite edited;repeat split;first[exact(F 0)|exact(F 1)|apply eq_reflexivity|exact peak|exact tt]. }
 assert(pay:derives J(Le(invoke Tree(fields i(replace_head(rn f W)a)))(rn f V)))by(eapply left_equality;[apply symmetry;exact eqcall|exact price]).
 assert(test':derives J(test i(replace_head(rn f W)a))).
 { destruct i;try apply eq_reflexivity.
   exact(Workspace.field _ _ _ _ _ 2(orig 2 _ _ eq_refl)). }
 assert(out:derives J(fact(rn f C)(Succ(rn f V))Tree(fields i(replace_head(rn f W)a)))).
 { apply install_locals with(W:=rn f W)(R:=rn f R);[exact md| | | |exact test'|exact pay].
   - intros [|j] lim;[eapply transitive;[exact(ArithmeticCallBounds.call_field J Tree(map(rn f)[s;h;W;k])2)|exact price]|apply B,lim].
   - destruct i;apply recover,rec.
   - destruct i;apply recover,orig. }
 unfold cap;rewrite fact_rename;eapply fact_equal;[exact eqcall|exact out].
Qed.

Lemma previous G V D W R k (md:derives G(ready V D W R k))(dW:derives G(Le(Succ k)W)):derives G(ready V D W R(Succ k)).
Proof. exact(and_intro _ _ _(and_left _ _ _ md)(and_intro _ _ _(and_left _ _ _(and_right _ _ _ md))
 (and_intro _ _ _ dW(and_right _ _ _(and_right _ _ _(and_right _ _ _ md)))))). Qed.
Lemma body G V D W R k A b tag h z (md:derives G(ready V D W R k))
 (B:derives G(Le b W))(L:derives G(Le h W))(C:derives G(cap V D(lam A b)(lam tag h)z k)):
 derives G(cap V D b h W k).
Proof. eapply(Fire.in_body _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ md) C).
 intros J f m x child;rewrite cap_ren;pose proof(m _ md)as mm;rewrite ready_ren in mm.
 exact(loose _ _ _ _ _ _ _ _ _ mm(m _ B)(m _ L) child).
Qed.
Lemma children G V D W R k f u l h z (md:derives G(ready V D W R k))(U:derives G(Le u W))(L:derives G(Le h W))
 (C:derives G(cap V D(ap f u)(ap l h)z k)):derives G(And(cap V D f l k k)(cap V D u h W k)).
Proof.
 eapply(DegreeCaps.inspect _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ md) C);intros i J g a m E test rec orig.
 pose proof(E 0)as S;pose proof(E 1)as H;cbn [fields nth]in S,H;unfold ap in S,H;rewrite ArithmeticBinaryConstructors.binary_rename in S,H.
 destruct i;cbn [fields nth]in S,H;try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact S];discriminate].
 pose proof(m _ md)as mm;rewrite ready_ren in mm;cbn [rename_formula];rewrite !cap_ren;apply and_intro.
 - exact(Nodes.move _ _ _ _ _ _ _ _ _ _ _ (ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ S)
    (ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ H)(E 3)(E 3)(rec 0 _ _ eq_refl)).
 - eapply loose;[exact mm|exact(m _ U)|exact(m _ L)|].
   exact(Nodes.move _ _ _ _ _ _ _ _ _ _ _ (ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ S)
    (ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ H)(eq_reflexivity _ _)(E 3)(rec 1 _ _ eq_refl)).
Qed.
Lemma rebuild G V D W R k A b tag h new marks z (md:derives G(ready V D W R k))
 (C:derives G(cap V D(lam A b)(lam tag h)z(Succ k)))(child:derives G(cap V D new marks W k))
 (AA:derives G(Le A W))(B:derives G(Le new W))(H:derives G(Le marks W))(Z:derives G(Le z W)):
 derives G(cap V D(lam A new)(lam tag marks)z k).
Proof.
 eapply(DegreeCaps.inspect _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ md) C);intros i J g a m E test rec orig.
 pose proof(E 0)as S;pose proof(E 1)as T;cbn [fields nth]in S,T;unfold lam in S,T;rewrite ArithmeticBinaryConstructors.binary_rename in S,T.
 destruct i;cbn [fields nth]in S,T;try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact S];discriminate].
 rewrite cap_ren;unfold lam;rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ md)as mm;rewrite ready_ren in mm;pose proof(m _ child)as cc;rewrite cap_ren in cc.
 assert(nums:derives J(numbers(rn g W)(rn g R)(a 4)(a 5)(a 8)(a 9)(a 10)))by
 (apply and_intro;[exact(orig 0 _ _ eq_refl)|apply and_intro;[exact(orig 1 _ _ eq_refl)|exact(orig 2 _ _ eq_refl)]]).
 pose(out:=Nodes.lambda _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mm(m _ Z)(m _ AA)(m _ B)(m _ H)nums(right_equality _ _ _ _(E 2)test)cc).
 eapply(Nodes.move _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _) _ (eq_reflexivity _ _)(eq_reflexivity _ _) out).
 Unshelve. apply ArithmeticBinaryConstructors.binary_equal;[exact(ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ T)|apply eq_reflexivity].
Qed.
