(** Identify the replay conclusion with the judgment named by the live frame,
    even when its two domains, bodies or classifier were selected separately. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticBinaryConstructors.
From ManuscriptCutOffset Require Actions.
From ManuscriptFormationGraph Require CutFrames CutSpine RuleGraph CutAppDescent.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFundedBinders Require Shape Views Guards Children Agreement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation img mode e k z:=(CutSpine.act_term mode e k z).
Lemma node G (mode:bool) (e:env) lam k z l A B C D y n
 (old:derives G(model(e 1)(e 2)(Succ(e 1))))(raw:derives G(model(e 5)(e 6)(Succ(e 5))))(aux:derives G(Actions.physical e))
 (kn:derives G(Le k n))(sa:derives G(fact(e 2)(Succ(e 1))Scope[n;A]))(sb:derives G(fact(e 2)(Succ(e 1))Scope[Succ n;B]))
 (raise:derives G(if mode then row e Shift[Zero;z;l] else Eq z l))
 (dom:derives G(img mode e k z A C))(fam:derives G(img mode e(Succ k)l B D))
 (full:derives G(img mode e k z(binary(Agreement.tag lam)A B)y)):
 derives G(Eq y(binary(Agreement.tag lam)C D)).
Proof. destruct mode;[exact(Agreement.cut G e lam k z l A B C D y raw raise dom fam full)|
 exact(Agreement.offset G e lam k z l A B C D y n old raw aux kn sa sb raise dom fam full)]. Qed.
Theorem label G k mode (e w a im:env) m dm l Y
 (new:=Shape.image_regs k a w m dm im)(b:=CutAppDescent.below w(a 3)dm l(a 4)(im 4))
 (old:derives G(model(e 1)(e 2)(Succ(e 1))))(raw:derives G(model(e 5)(e 6)(Succ(e 5))))(aux:derives G(Actions.physical e))
 (kn:derives G(Le(w 5)(a 2)))(guard:derives G(RuleGraph.guard(e 1)(e 2)(Shape.rule k)a))
 (syn:derives G(Views.input k mode e w a Y))
 (raise:derives G(if mode then row e Shift[Zero;w 4;l] else Eq(w 4)l))
 (ims:Children.term_images G k mode e w b a im):derives G(Eq(RuleGraph.label(Shape.rule k)new)Y).
Proof.
 pose(scope:=snd(Guards.original _ k _ _ _ guard)).
 pose(co:=fun flag (i j:nat)(u:term) => node G mode e flag(w 5)(w 4)l(a i)(a j)(im i)(im j)u(a 2)old raw aux kn).
 destruct k;pose(h:=and_right _ _ _(and_right _ _ _ syn));pose(wires:=and_right _ _ _ h).
 all:eapply ArithmeticEquality.transitivity;[|exact(ArithmeticEquality.symmetry _ _ _(and_left _ _ _ h))].
 all:first[apply ArithmeticTypedSourceApplicationRules.tj_equal|apply ArithmeticTypedSourceApplicationRules.ej_equal].
 all:try apply eq_reflexivity.
 all:apply ArithmeticEquality.symmetry.
 all:first[solve[eapply Agreement.sort;[exact raw|exact aux|first[exact(and_right _ _ _ wires)|exact(and_right _ _ _(and_right _ _ _ wires))]]]|
 let solve_node flag i j:=eapply(co flag i j _);[exact(scope i ltac:(cbn;lia))|exact(scope j ltac:(cbn;lia))|exact raise|
 exact(ims i ltac:(cbn;lia))|exact(ims j ltac:(cbn;lia))|first[exact(and_left _ _ _ wires)|exact(and_left _ _ _(and_right _ _ _ wires))|exact(and_right _ _ _ wires)|exact(and_right _ _ _(and_right _ _ _ wires))]]in
 first[solve_node false 4 5|solve_node true 4 6|solve_node false 4 6|solve_node false 5 7|solve_node true 4 7|solve_node true 5 8]].
Qed.
Print Assumptions label.
