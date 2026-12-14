(** Retarget the head of an existing peak witness to a typing bound.
    The recursive cap rows are shared in the same table. *)
From Stdlib Require Import List Lia.
From ManuscriptPositiveDescent Require HeadGrade.
From ManuscriptDegreeDescent Require Import DegreeCaps Rehead StayedLambda.
From ManuscriptPassLabels Require Import CertificateLabels.
From ManuscriptArithmeticTyping Require Import GradeInduction TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticMaximumFunctionality ArithmeticCallBounds
 ArithmeticSourceModelWitnesses ArithmeticCallSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Lemma paired_ren f L M V H n D E c s h T g:rename_formula f(paired L M V H n D E c s h T g)=
 paired(rn f L)(rn f M)(rn f V)(rn f H)(rn f n)(rn f D)(rn f E)(rn f c)(rn f s)(rn f h)(rn f T)(rn f g).
Proof. unfold paired,typed,CertificateLabels.row;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma wires G L M V H n D E c s h T g x y (p:derives G(paired L M V H n D E c s h T g))
 (X:derives G(Eq s x))(Y:derives G(Eq h y)):derives G(paired L M V H n D E c x y T g).
Proof.
 apply and_intro;[eapply(ArithmeticFactTransport.transport _ _ _ _ [n;D;E;c;s;T;g]);[|exact(and_left _ _ _ p)]|
 eapply two_equal;[apply eq_reflexivity|exact Y|exact(and_right _ _ _ p)]].
 repeat split;first[apply eq_reflexivity|exact X|exact tt].
Qed.
Theorem rehead G W R V C TV TH LV LH n D E c s h T g x k z
 (caps:derives G(table V W R C))(raw:derives G(ArithmeticCheckerFacts.model W R(Succ W)))
 (six:derives G(TypingProgram.model TV R(Succ W)TH))(labels:derives G(CertificateLabels.model LV LH))
 (P:derives G(paired LV LH TV TH n D E c s h T g))(H:derives G(cap V C s h x k))
 (grade:derives G(Le g z))(room:derives G(Le(invoke Tree[s;h;z;k])V)):derives G(cap V C s h z k).
Proof.
 eapply(DegreeCaps.inspect_locals _ _ _ _ _ _ _ _ _ _ caps H);intros i J f a mv B F guard rec orig.
 pose proof(mv _ caps)as md;unfold table in md;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename in md.
 pose proof(mv _ room)as price;cbn [rename_formula] in price;rewrite ArithmeticCallSyntax.invoke_rename in price.
 pose proof(F 3)as peak;rewrite entry in peak.
 assert(eqcall:derives J(Eq(invoke Tree(fields i(replace_head(rn f z)a)))(invoke Tree(map(rn f)[s;h;z;k])))).
 { apply ArithmeticFactTransport.call_equal;rewrite edited;repeat split;first[exact(F 0)|exact(F 1)|apply eq_reflexivity|exact peak|exact tt]. }
 assert(pay:derives J(Le(invoke Tree(fields i(replace_head(rn f z)a)))(rn f V)))by(eapply left_equality;[apply symmetry;exact eqcall|exact price]).
 assert(test':derives J(test i(replace_head(rn f z)a))).
 { destruct i;try apply eq_reflexivity.
   pose proof(mv _ P)as p;rewrite paired_ren in p.
   pose proof(wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p (symmetry _ _ _(F 0))(symmetry _ _ _(F 1)))as lam.
   pose proof(mv _ raw)as r;rewrite model_rename in r.
   pose proof(mv _ six)as mt;rewrite TypingViews.model_ren in mt.
   pose proof(mv _ labels)as ml;unfold CertificateLabels.model in ml;
   rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename in ml.
   assert(nums:derives J(numbers(rn f W)(rn f R)(a 4)(a 5)(a 8)(a 9)(a 10)))by
     (apply and_intro;[exact(orig 0 _ _ eq_refl)|apply and_intro;[exact(orig 1 _ _ eq_refl)|exact(orig 2 _ _ eq_refl)]]).
   eapply left_equality;[exact(HeadGrade.head_grade _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mt ml r lam nums)|exact(mv _ grade)]. }
 assert(out:derives J(fact(rn f C)(Succ(rn f V))Tree(fields i(replace_head(rn f z)a)))).
 { apply install_locals with(W:=rn f W)(R:=rn f R);[exact md| | | |exact test'|exact pay].
   - intros [|j] lim;[eapply transitive;[exact(ArithmeticCallBounds.call_field J Tree(map(rn f)[s;h;z;k])2)|exact price]|apply B,lim].
   - destruct i;apply recover,rec.
   - destruct i;apply recover,orig. }
 unfold cap;rewrite fact_rename;eapply fact_equal;[exact eqcall|exact out].
Qed.

(** At a hit, rank=max(Succ i,j)=Succ k. A typed operand of grade i
    can therefore occupy an active operator slot after substitution. *)
Theorem operand G W R V C TV TH LV LH n D E c u v A i x k j
 (caps:derives G(table V W R C))(raw:derives G(ArithmeticCheckerFacts.model W R(Succ W)))
 (six:derives G(TypingProgram.model TV R(Succ W)TH))(labels:derives G(CertificateLabels.model LV LH))
 (P:derives G(paired LV LH TV TH n D E c u v A i))(H:derives G(cap V C u v x k))
 (fired:derives G(fact R(Succ W)Maximum[Succ i;j;Succ k]))
 (room:derives G(Le(invoke Tree[u;v;k;k])V)):derives G(cap V C u v k k).
Proof. eapply rehead;[exact caps|exact raw|exact six|exact labels|exact P|exact H| |exact room].
 apply ArithmeticDiscreteOrder.reflects;exact(and_left _ _ _ (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ raw fired)).
Qed.
Print Assumptions rehead.
Print Assumptions operand.
