(** Inputs at one firing application. The two child certificates come from
    the current pass. The cut which fixes the caller's result uses the
    original operand. The operand equation points from old to processed. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses
 ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram PassRows.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptPositiveDescent Require TypedCap.
From ManuscriptReachSetup Require Models.
From ManuscriptHitCommon Require Edge.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).
Definition raw(e:env):=model(e 2)(e 3)(Succ(e 2)).
Definition pass(e a:env):=DegreeProgram.table(a 17)(e 2)(e 3)(a 18).
Definition hit(a:env):=DegreeProgram.link(a 17)(a 18)(a 0)(a 3)(a 4)(a 5)(a 6)(a 7)(a 8)(Succ Zero).
Definition pair(e:env):=CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8).
Definition product(a:env):=TypingProgram.prod(a 9)(a 10)(a 11)(a 12).
Definition fn(e a:env):=pair e(a 1)(a 3)(a 4)(product a)(e 9).
Definition arg(e a:env):=pair e(a 2)(a 5)(a 6)(a 11)(a 13).
Definition natural(e:env)t k:=fact(e 3)(Succ(e 2))Natural[t;k].
Definition cut(e a:env):=fact(e 3)(Succ(e 2))Substitute[Zero;a 16;a 12;a 15].
Definition operand_edge(e a:env):=Edge.path(e 0)(e 1)(e 6)(a 16)(a 5).
Definition operator_edge(e a:env):=Edge.path(e 0)(e 1)(e 6)(a 19)(a 3).
Definition input(e a:env):=And(raw e)(And(Body.models e)(And(pass e a)(And(hit a)
 (And(fn e a)(And(arg e a)(And(natural e(a 9)(a 13))(And(natural e(a 10)(a 14))
 (And(cut e a)(operand_edge e a))))))))).
Record site G e a : Type := {
 source: Models.models G (e 2)(e 3)(e 0)(e 1)(e 4)(e 5);
 machine: derives G(pass e a); fires: derives G(hit a);
 operator: derives G(fn e a); operand: derives G(arg e a);
 domain_grade: derives G(natural e(a 9)(a 13)); family_grade: derives G(natural e(a 10)(a 14));
 old_cut: derives G(cut e a); argument_path: derives G(operand_edge e a)
}.
Arguments source {_ _ _}. Arguments machine {_ _ _}. Arguments fires {_ _ _}.
Arguments operator {_ _ _}. Arguments operand {_ _ _}. Arguments domain_grade {_ _ _}.
Arguments family_grade {_ _ _}. Arguments old_cut {_ _ _}. Arguments argument_path {_ _ _}.
Lemma unpack G e a (row:derives G(input e a)):site G e a.
Proof.
 pose(rr:=and_left _ _ _ row);pose(t1:=and_right _ _ _ row);pose(m:=and_left _ _ _ t1).
 pose(t2:=and_right _ _ _ t1);pose(t3:=and_right _ _ _ t2);pose(t4:=and_right _ _ _ t3).
 pose(t5:=and_right _ _ _ t4);pose(t6:=and_right _ _ _ t5);pose(t7:=and_right _ _ _ t6).
 pose(t8:=and_right _ _ _ t7).
 exact(Build_site _ _ _ (Models.Build_models _ _ _ _ _ _ _ rr(and_left _ _ _ m)(and_right _ _ _ m))
  (and_left _ _ _ t2)(and_left _ _ _ t3)(and_left _ _ _ t4)(and_left _ _ _ t5)
  (and_left _ _ _ t6)(and_left _ _ _ t7)(and_left _ _ _ t8)(and_right _ _ _ t8)).
Qed.
Lemma pack G e a (s:site G e a):derives G(input e a).
Proof.
 destruct s as [m pass0 fire f u i j c edge];destruct m as [r h k].
 unfold input,Body.models;repeat first[assumption|apply and_intro].
Qed.
Lemma small e a:bounded(input e a).
Proof.
 unfold input,Body.models. apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
 apply bounded_and;[apply bounded_and;apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded|].
 apply bounded_and;[apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded|].
 apply bounded_and;[apply fact_bounded|].
 do 2 (apply bounded_and;[apply bounded_and;apply fact_bounded|]).
 do 3 (apply bounded_and;[apply fact_bounded|]). apply Edge.small.
Qed.
Lemma move G J f e a (m:ArithmeticSourceModelWitnesses.extends G J f)(s:site G e a):site J(act f e)(act f a).
Proof.
 constructor;[exact(Models.move _ _ _ _ _ _ _ _ _ m(source s))| | | | | | | |].
 - pose proof(m _ (machine s))as h;unfold pass in h;
   rewrite PassRows.table_ren in h;exact h.
 - pose proof(m _ (fires s))as h;unfold hit,DegreeProgram.link in h;rewrite fact_rename in h;exact h.
 - pose proof(m _ (operator s))as h;unfold fn,pair,product in h;rewrite TypedCap.paired_ren,Body.prod_ren in h;exact h.
 - pose proof(m _ (operand s))as h;unfold arg,pair in h;rewrite TypedCap.paired_ren in h;exact h.
 - pose proof(m _ (domain_grade s))as h;unfold natural in h;rewrite fact_rename in h;exact h.
 - pose proof(m _ (family_grade s))as h;unfold natural in h;rewrite fact_rename in h;exact h.
 - pose proof(m _ (old_cut s))as h;unfold cut in h;rewrite fact_rename in h;exact h.
 - pose proof(m _ (argument_path s))as h;unfold operand_edge in h;rewrite Edge.path_ren in h;exact h.
Qed.
