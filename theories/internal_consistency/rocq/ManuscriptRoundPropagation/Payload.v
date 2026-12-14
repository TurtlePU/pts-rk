(** The induction payload belongs to one recorded digit. It carries the
    sampled value, remaining peak and a common proof for typing and labels. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticOrderDeductions ArithmeticBoundedDigits ArithmeticCallBounds
 ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDiscreteOrder.
From ManuscriptRoundPropagation Require Export TapeFold Bank Room.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition fits (b:env)v:=And(Le(b 0)v)(And(Le(b 2)v)(And(Le(b 4)v)(Le(b 6)v))).
Definition remaining len i k:=Or(Eq len(Add(Succ i)k))(And(Eq len i)(Eq k Zero)).
Definition witness (e p:env)i x (a:env):=let v:=a 6 in let k:=a 7 in let b:=offset 9 a in
 And(Eq x(record_code a))(And(selected e i v)(And(Le(a 0)v)(And(remaining(e 0)i k)
 (And(fits b v)(And(Bank.models b)(Bank.evidence p b(a 8)(a 2)(a 3)k)))))).
Definition template:=witness(tailvars 19)(tailvars 33)(Var 17)(Var 18)Var.
Definition packet e p i x:=locals 17(pool e)template([i;x]++front 14 e)p.
Definition code:=packet(tailvars 2)(tailvars 16)(Var 0)(Var 1).
Lemma witness_sub e p i x a f:subst_formula f(witness e p i x a)=
 witness(mapped(st f)e)(mapped(st f)p)(st f i)(st f x)(mapped(st f)a).
Proof. unfold witness,remaining,fits;cbn [subst_formula];rewrite record_sub,selected_sub,Bank.models_sub,Bank.evidence_sub;reflexivity. Qed.
Lemma witness_ren e p i x a f:rename_formula f(witness e p i x a)=
 witness(mapped(rn f)e)(mapped(rn f)p)(rn f i)(rn f x)(mapped(rn f)a).
Proof. unfold witness,remaining,fits;cbn [rename_formula];rewrite record_ren,selected_ren.
 rewrite <-ArithmeticDomainSyntax.variables_substitution,Bank.models_sub.
 rewrite <-ArithmeticDomainSyntax.variables_substitution,Bank.evidence_sub.
 unfold Bank.models,Bank.evidence,CertificateLabels.paired,CertificateLabels.row,DegreeCaps.cap,GradeInduction.typed;unfold mapped,offset;
 repeat rewrite ArithmeticSubstitutionComposition.term_variables;reflexivity.
Qed.
Lemma packet_ren e p i x f:rename_formula f(packet e p i x)=packet(mapped(rn f)e)(mapped(rn f)p)(rn f i)(rn f x).
Proof. unfold packet;rewrite locals_ren,map_app,front_map;reflexivity. Qed.
Lemma exact_ready e p i x a:RoundLogic.call template(front 17 a++([i;x]++front 14 e))p=witness e p i x a.
Proof. unfold RoundLogic.call,template;rewrite witness_sub;reflexivity. Qed.
Lemma exact_code e p i x:property code e p i x=packet e p i x.
Proof. unfold property,RoundLogic.call,code,packet;rewrite locals_sub,map_app,front_map;reflexivity. Qed.
Lemma small:bounded code.
Proof. apply locals_bounded;unfold template,witness;apply bounded_and;[constructor|apply bounded_and;[apply ArithmeticBoundedDigits.digit_bounded|]].
 apply bounded_and;[constructor|apply bounded_and;[unfold remaining;repeat constructor|]].
 apply bounded_and;[unfold fits;repeat constructor|apply bounded_and;[apply Bank.models_small|apply Bank.evidence_small]].
Qed.
Lemma write G e p i x a (B:forall j,j<17->derives G(Le(a j)(pool e)))(H:derives G(witness e p i x a)):derives G(packet e p i x).
Proof. apply(introduce _ 17 _ template _ p a B);rewrite exact_ready;exact H. Qed.
Definition read G e p i x Z (P:derives G(packet e p i x))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall a,derives J(witness(mapped(rn f)e)(mapped(rn f)p)(rn f i)(rn f x)a)->
 derives J(rename_formula f Z)):derives G Z.
Proof. eapply(eliminate _ 17 _ template _ p _ P);intros J f m a B H;rewrite map_app,front_map in H.
 change (derives J(RoundLogic.call template(front 17 a++([rn f i;rn f x]++front 14(mapped(rn f)e)))(mapped(rn f)p))) in H.
 rewrite exact_ready in H;exact(use _ _ m _ H). Qed.
Lemma current_peak G len i k r (pos:derives G(remaining len i k))(strict:derives G(Le(Succ i)len))(bal:derives G(Eq len(Add(Succ i)r))):
 derives G(Eq k r).
Proof. eapply or_elim;[exact pos| |].
 - apply(ArithmeticAdditionCancellation.cancel_left _ _ _ (Succ i));eapply transitivity;[apply symmetry,here|apply under;exact bal].
 - apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply right_equality;[eapply and_left,here|apply under;exact strict].
Qed.
Lemma after_positive G len i r k (bal:derives G(Eq len(Add(Succ i)r)))(pos:derives G(Eq r(Succ k))):
 derives G(remaining len(Succ i)k).
Proof. apply or_left;eapply transitivity;[exact bal|]. eapply transitivity;[apply addition_right,pos|].
 eapply transitivity;[apply arithmetic,addition_successor|apply symmetry,ArithmeticSuccessorDeductions.left_successor]. Qed.
Lemma after_zero G len i r (bal:derives G(Eq len(Add(Succ i)r)))(z:derives G(Eq r Zero)):
 derives G(remaining len(Succ i)Zero).
Proof. apply or_right,and_intro;[|apply eq_reflexivity]. eapply transitivity;[exact bal|].
 eapply transitivity;[apply addition_right,z|apply arithmetic,addition_zero]. Qed.
Lemma finish G len k (P:derives G(remaining len len k)):derives G(Eq k Zero).
Proof. eapply or_elim;[exact P| |eapply and_right,here].
 apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply right_equality;[apply symmetry,here|apply ArithmeticAdditionCancellation.extend_right].
Qed.
