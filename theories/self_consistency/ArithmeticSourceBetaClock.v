(** Prepend the original head beta step to the recovered raw contractum
    clock. All scopes come from the child or contractum readback. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourcePackets ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticBetaPrefix
 ArithmeticWeakReadbackConstructors ArithmeticSourceBetaClockBounds ArithmeticSourceSubstitutionReadbackPrice ArithmeticTypedSourceApplicationReadback ArithmeticReadbackWitness.
Module ArithmeticSourceBetaClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation nf:=ArithmeticNormalizedFacts.fact.
Local Abbreviation rd:=ArithmeticNormalizedProgram.ReadN.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation nmodel:=ArithmeticNormalizedFacts.model.
Local Abbreviation readable:=ArithmeticTypedSourceApplicationReadback.readable.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation redex:=ArithmeticBetaPrefix.redex.
Local Abbreviation marker:=ArithmeticBetaPrefix.marker.
Local Abbreviation fee:=ArithmeticSourceBetaClockBounds.cost.
Local Abbreviation read_field:=ArithmeticSourceSubstitutionReadbackPrice.read_field.
Local Opaque iterate.
Definition lift_scope G Z B V R N n t d u L (M:derives G (conditions Z)) (C:derives G (Le (iterate 256 L) (syntax_bound Z)))
 (S:derives G (Le B L)) (A:derives G (Le V L)) (MR:derives G (model B R (Succ B))) (MN:derives G (nmodel V R (Succ B) N (Succ V)))
 (D:derives G (nf N (Succ V) rd [n;t;d;u])):derives G (raw (syntax_table Z) (Succ(syntax_bound Z)) Scope [n;t]).
Proof.
 eapply (ArithmeticReadbackScopes.scoped _ ArithmeticReadbackScopeSyntax.NormalRead false);[|exact MR|exact (original_model _ _ M)|exact MN|exact D].
 eapply transitive;[exact (ArithmeticSourceBetaClockBounds.scopes G B V L S A)|eapply transitive;[apply (height_monotone 56 256);lia|exact C]].
Defined.
Definition component G P Z n t d u L (M:derives G (conditions Z)) (C:derives G (Le (iterate 256 L) (syntax_bound Z)))
 (S:derives G (Le (syntax_bound P) L)) (A:derives G (Le (normal_bound P) L)) (MP:derives G (conditions P))
 (D:derives G (read P n t d u)):derives G (raw (syntax_table Z) (Succ(syntax_bound Z)) Scope [n;t]).
Proof. exact (lift_scope G Z _ _ _ _ n t d u L M C S A (original_model _ _ MP) (normal_model _ _ MP) D). Defined.
Theorem from_clock G P Z W R B V J N n a t x s ca A ct T cx X d u L
 (MP:derives G (conditions P)) (M:derives G (conditions Z)) (RW:derives G (model W R (Succ W)))
 (BJ:derives G (model B J (Succ B))) (VN:derives G (nmodel V J (Succ B) N (Succ V)))
 (S:derives G (Le (iterate 256 L) (syntax_bound Z))) (C:derives G (Le (iterate 256 L) (normal_bound Z)))
 (P0:derives G (Le (syntax_bound P) L)) (P1:derives G (Le (normal_bound P) L)) (BW:derives G (Le W L)) (B0:derives G (Le B L)) (V0:derives G (Le V L))
 (DA:derives G (read P n a ca A)) (DT:derives G (read P (Succ n) t ct T)) (DX:derives G (read P n x cx X))
 (OS:derives G (raw R (Succ W) Substitute [Zero;x;t;s])) (RU:derives G (nf N (Succ V) rd [n;s;d;u])):
 derives G (And (readable Z n (redex a t x) u) (readable Z n s u)).
Proof.
 assert (small:forall i,derives G (Le (nth i [n;s;d;u] Zero) L)).
 { intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [n;s;d;u] i RU)|exact V0]. }
 assert (cost:derives G (Le (fee n a t x s d u) (normal_bound Z))).
 { eapply transitive;[|exact C];apply ArithmeticSourceBetaClockBounds.bound.
   intros [|[|[|[|[|[|[|i]]]]]]];cbn [nth];first [exact (small 0)|exact (small 1)|exact (small 2)|exact (small 3)|
   eapply transitive;[first [exact (read_field _ _ _ _ _ _ 1 DA)|exact (read_field _ _ _ _ _ _ 1 DT)|exact (read_field _ _ _ _ _ _ 1 DX)]|exact P1]|destruct i;apply zero]. }
 assert (VZ:derives G (Le V (normal_bound Z))) by (eapply transitive;[exact V0|eapply transitive;[apply increasing|exact C]]).
 assert (BZ:derives G (Le B (syntax_bound Z))) by (eapply transitive;[exact B0|eapply transitive;[apply increasing|exact S]]).
 pose proof (ArithmeticRelativeModelCarrier.two_model_fact G V (normal_bound Z) B (syntax_bound Z) J (syntax_table Z) N (normal_table Z) rd [n;s;d;u] VZ BZ BJ (original_model _ _ M) VN (normal_model _ _ M) RU) as right.
 assert (WZ:derives G (Le W (syntax_bound Z))) by (eapply transitive;[exact BW|eapply transitive;[apply increasing|exact S]]).
 assert (weak:derives G (nf (normal_table Z) (Succ(normal_bound Z)) ArithmeticNormalizedProgram.WeakTarget [n;redex a t x;marker;s])).
 { eapply ArithmeticBetaPrefix.weak;[exact (normal_model _ _ M)|eapply transitive;[apply ArithmeticSourceBetaClockBounds.first|exact cost]|
 eapply transitive;[apply ArithmeticSourceBetaClockBounds.second|exact cost]|exact (component G P Z _ _ _ _ L M S P0 P1 MP DA)|
 exact (component G P Z _ _ _ _ L M S P0 P1 MP DT)|exact (component G P Z _ _ _ _ L M S P0 P1 MP DX)|
 exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ WZ RW (original_model _ _ M) OS)|exact (lift_scope G Z B V J N n s d u L M S B0 V0 BJ VN RU)|
 eapply transitive;[apply ArithmeticSourceBetaClockBounds.weak|exact cost]]. }
 apply and_intro;[eapply (ArithmeticReadbackWitness.introduce _ _ _ _ _ _ (binary CConversion marker d))|eapply ArithmeticReadbackWitness.introduce;exact right].
 eapply ArithmeticWeakReadbackConstructors.expand;[exact (normal_model _ _ M)|exact weak|exact right|eapply transitive;[apply ArithmeticSourceBetaClockBounds.normal|exact cost]].
Qed.
End ArithmeticSourceBetaClock.
Print Assumptions ArithmeticSourceBetaClock.from_clock.
