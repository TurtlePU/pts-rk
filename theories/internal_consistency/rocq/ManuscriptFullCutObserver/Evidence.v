(** A surviving variable records its real bump and the depth that fixes its
    cutoff. A binder records both chosen grade codes, including lambda's marks. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionComposition ArithmeticCallCongruence ArithmeticIndexBump ArithmeticNaturalFunctionality
 ArithmeticAdditionCancellation ArithmeticArgumentPruning ArithmeticBinaryConstructors.
From ManuscriptShiftNodes Require Node Edges.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptFormationGraph Require TaggedReplay.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFullCutObserver Require Children Observe Schema.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions SubjectTags.
Local Abbreviation rn:=rename_term.
Definition literal (e:env) op (a b:env) n k:=match op with
 |sort_case=>Eq(a 4)(b 4)
 |variable_case=>And(Schema.num e[e 12;n])(And(Schema.num e[a 0;Succ(Add n k)])(ArithmeticIndexBump.bump k(b 5)(a 5)))
 |product_case=>And(Eq(a 6)(b 6))(Eq(a 7)(b 7))
 |lambda_case=>And(Eq(a 7)(b 7))(Eq(a 8)(b 8))
 |_=>Eq Zero Zero end.
Lemma moved e op a b n k f:rename_formula f(literal e op a b n k)=literal(act f e)op(act f a)(act f b)(rn f n)(rn f k).
Proof. destruct op;cbn[literal rename_formula];unfold Schema.num;repeat rewrite fact_rename;reflexivity. Qed.
Lemma lambda_marks G a b v (r:Edges.ranks G lambda_case a b):
 derives G(Eq(Node.marks lambda_case b v)(binary TLam(SubjectTags.grades(a 7)(a 8))(v 3))).
Proof.
 unfold Node.marks;cbn[TaggedReplay.labels];apply ArithmeticBinaryConstructors.binary_equal;[|apply eq_reflexivity].
 unfold grades;apply ArithmeticBinaryConstructors.binary_equal;apply ArithmeticCallCongruence.pair_equal;
 first[apply eq_reflexivity|apply ArithmeticEquality.symmetry;exact(fst r)|apply ArithmeticEquality.symmetry;exact(snd r)].
Qed.
Lemma cutoff G e a k j n z (raw:derives G(ArithmeticCheckerFacts.model(e 1)(e 2)(Succ(e 1))))
 (root:derives G(Schema.num e[e 12;n]))(current:derives G(Schema.num e[a;Succ(Add n k)]))
 (other:derives G(Schema.num e[e 12;z]))(at_other:derives G(Schema.num e[a;Succ(Add z j)])):
 derives G(Eq k j).
Proof.
 pose(same:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ raw root other).
 pose(level:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ raw current at_other).
 eapply ArithmeticAdditionCancellation.cancel_left with(u:=z).
 eapply ArithmeticEquality.transitivity;[eapply ArithmeticEquality.addition;[apply ArithmeticEquality.symmetry;exact same|apply eq_reflexivity]|].
 eapply imp_elim;[apply arithmetic,successor_injective|exact level].
Qed.
Theorem view G e op a b n k j full marks u base
 (md:derives G(ArithmeticCheckerFacts.model(e 1)(e 2)(Succ(e 1))))
 (p:Children.input G e a j full marks u base)(old:derives G(literal e op a b n k)):
 Observe.retained G op a b j.
Proof.
 destruct op;try exact tt;try exact old;try exact(and_left _ _ _ old,and_right _ _ _ old).
 pose(rest:=and_right _ _ _ old).
 pose(eq:=cutoff _ _ _ _ _ _ _ md(and_left _ _ _ old)(and_left _ _ _ rest)(Children.base p)(Children.level p)).
 pose(tr:=eq_subst G k j(ArithmeticIndexBump.bump(Var 0)(shift_term(b 5))(shift_term(a 5)))eq).
 unfold inst in tr;rewrite !ArithmeticIndexBump.bump_subst,!ArithmeticEquality.instantiate_shift_term in tr.
 exact(tr(and_right _ _ _ rest)).
Qed.
Print Assumptions lambda_marks.
Print Assumptions view.
