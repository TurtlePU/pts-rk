(** For a non-lambda normalized function the original Typing rule types the
    actual normal application as soon as the selected codomain is sorted.
    The literal normalized-operand substitution and its ReadN clock come
    from the stored codomain history. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticTypedEnvironmentSyntax ArithmeticArgumentPruning ArithmeticFormulaActions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticCallSyntax ArithmeticFusedZeroSelection ArithmeticBinaryConstructors ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceParallelEntries
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticTypedSourceImages ArithmeticTypedSourcePackets ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedSourceTransfer ArithmeticNormalAtomicView ArithmeticAtomicNormalPromotion ArithmeticTypingLocalConstructors ArithmeticNormalConstructors ArithmeticGreedyDestinationReceipt
 ArithmeticGreedyBoundedEndpoint ArithmeticGreedyLocalPrice ArithmeticSelectedSourceHistories ArithmeticSourceTypedEndpoint ArithmeticWorkerTransportNeutral
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFusedZeroFrameWitnesses ArithmeticModelCarrier
 ArithmeticTypedSourceReadbackWindow ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticDiscreteOrder.
Module ArithmeticSourceNeutralEndpoint.
Import ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation fs:=(nat->term).
Local Abbreviation app:=(binary TApp).
Local Abbreviation sort:=ArithmeticTypedSourcePackets.sort.
Local Abbreviation reads:=ArithmeticTypedSourcePackets.read.
Local Abbreviation data:=ArithmeticTypedSourceApplicationCases.data.
Local Abbreviation node:=ArithmeticTypedSourceApplicationCases.node.
Local Abbreviation nf:=ArithmeticNormalizedFacts.fact.
Local Abbreviation query:=ArithmeticNormalizedProgram.query.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation incl:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation aux:=ArithmeticTypedSourceTransfer.auxiliary.
Local Abbreviation num:=ArithmeticTypedSourceTransfer.numeric.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation receipt:=ArithmeticGreedyDestinationReceipt.receipt.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation T:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation N:=ArithmeticNormalizedProgram.Normal.
Local Abbreviation A:=ArithmeticNormalizedProgram.AtomicNormal.
Local Abbreviation R:=ArithmeticNormalizedProgram.ReadN.
Local Opaque iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Definition queries n D F X z:=sum [query T [n;D;app F X;z];query A [n;app F X]].
Lemma queries_sub n D F X z s:subst_term s (queries n D F X z)=queries (subst_term s n)(subst_term s D)(subst_term s F)(subst_term s X)(subst_term s z).
Proof. unfold queries,sum,query;cbn [fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma cost:height (queries (Var 0)(Var 1)(Var 2)(Var 3)(Var 4))<=512. Proof. vm_compute;lia. Qed.
Definition enough G n D F X z v (B:forall i,derives G (Le (nth i [n;D;F;X;z] Zero) (iterate 301 v))):
 derives G (Le (queries n D F X z) (iterate 1356 v)).
Proof.
 pose proof (expression_bound (queries (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)) G _ _ B) as h;rewrite queries_sub in h.
 eapply transitive with (t:=iterate (512+301) v);[rewrite iterate_add;eapply transitive;[exact h|apply height_monotone;exact cost]|apply height_monotone;lia].
Defined.
Definition script G P Z (p w:fs) k z y j (MP:derives G (conditions P)) (MZ:derives G (conditions Z)) (IN:derives G (incl P Z))
 (D:derives G (data P p (Some k) w)) (U:derives G (typing Z (p 0)(p 1) z (sort (w 16)))) (NZ:derives G (normal Z (p 0) z))
 (B:derives G (Le (queries (p 0)(p 1)(node (Some k)(w 0)(w 1))(w 2) z) (normal_bound Z)))
 (H:derives G (ArithmeticGreedyDestinationReceipt.matrix (syntax_bound Z)(syntax_table Z)(normal_bound Z)(normal_table Z)(p 0)(w 11)(w 2) z y j)):
 derives G (typed Z (p 0)(p 1)(app (node (Some k)(w 0)(w 1))(w 2)) z (w 16)).
Proof.
 pose proof (and_left _ _ _ D) as child.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ child))) as df.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child)))) as dx.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child)))) as form0.
 pose proof (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ df) as tf.
 pose proof (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ dx) as tx.
 pose proof (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ df) as nf0.
 pose proof (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ dx) as nx.
 pose proof (ArithmeticTypedSourceImages.self _ _ _ _ _ _ _ _ _ dx) as xx.
 pose (F:=node (Some k)(w 0)(w 1)).
 assert (af:derives G (nf (normal_table P)(Succ(normal_bound P)) A [p 0;F])).
 { destruct k;unfold F,node;cbn [ArithmeticWorkerTransportNeutral.head_term];eapply ArithmeticNormalAtomicView.normal_atomic;[discriminate|exact (normal_model _ _ MP)|exact nf0|discriminate|exact (normal_model _ _ MP)|exact nf0|discriminate|exact (normal_model _ _ MP)|exact nf0|discriminate|exact (normal_model _ _ MP)|exact nf0]. }
 pose proof (normal_model _ _ MZ) as m.
 apply and_intro.
 - eapply (ArithmeticTypingLocalConstructors.application G (syntax_bound Z)(normal_bound Z)(syntax_table Z)(normal_table Z) (p 0)(p 1) F (w 2)(w 10)(w 11) z (w 6)(w 2)(w 14)(w 15)(w 16)(w 17) j y);
   [exact m|exact (original_model _ _ MZ)|exact (aux _ _ _ T _ IN tf)|exact (aux _ _ _ T _ IN tx)|exact (aux _ _ _ T _ IN tx)|
    eapply (aux _ _ _ T _ IN);get form0|eapply (aux _ _ _ T _ IN);get form0|exact U|exact NZ|exact (aux _ _ _ R _ IN xx)|eapply and_right;exact H|
    eapply (num _ _ _ Natural _ IN);get form0|eapply (num _ _ _ Natural _ IN);get form0|eapply and_left;exact H|].
   eapply transitive;[|exact B];unfold queries;ArithmeticFusedZeroSelection.pick.
 - apply and_intro;[|apply and_intro;assumption].
   eapply ArithmeticAtomicNormalPromotion.atomic_normal;[exact m|].
   eapply (ArithmeticNormalConstructors.node G ArithmeticBinaryConstructors.AppNode);[exact m|exact (aux _ _ _ A _ IN af)|exact (aux _ _ _ N _ IN nx)|].
   eapply transitive;[|exact B];unfold queries;ArithmeticFusedZeroSelection.pick.
Defined.
Lemma queries_ren n D F X z f:rename_term f (queries n D F X z)=queries (rename_term f n)(rename_term f D)(rename_term f F)(rename_term f X)(rename_term f z).
Proof. unfold queries,sum,query;cbn [fold_right rename_term];rewrite !ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Definition from_receipt G P Z (p w:fs) k z (MP:derives G (conditions P)) (MZ:derives G (conditions Z)) (IN:derives G (incl P Z))
 (D:derives G (data P p (Some k) w)) (U:derives G (typing Z (p 0)(p 1) z (sort (w 16)))) (NZ:derives G (normal Z (p 0) z))
 (B:derives G (Le (queries (p 0)(p 1)(node (Some k)(w 0)(w 1))(w 2) z) (normal_bound Z))) (H:derives G (receipt Z (p 0)(w 11)(w 2) z)):
 derives G (typed Z (p 0)(p 1)(app (node (Some k)(w 0)(w 1))(w 2)) z (w 16)).
Proof.
 eapply (eliminate 2 _);[|exact H];unfold raise;rewrite ArithmeticSourceTypedEndpoint.typed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticTypedSourceApplicationCases.node_rename.
 match goal with |-derives (?X::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 2 (normal_bound Z) G X) as m;pose proof (here K X) as h end.
 set (f:=fun i=>2+i).
 eapply (script _ (rename_parameters f P)(rename_parameters f Z)(ArithmeticTypedSourceApplicationCases.act f p)(ArithmeticTypedSourceApplicationCases.act f w) k (up 2 z)(Var 1)(Var 0)).
 - carry m MP conditions_rename. - carry m MZ conditions_rename. - carry m IN ArithmeticTypedSourceTransfer.includes_rename.
 - carry m D ArithmeticTypedSourceApplicationCases.data_rename.
 - pose proof (m _ U) as h0;rewrite typing_rename in h0;unfold sort in h0;rewrite ArithmeticArgumentPruning.unary_rename in h0;exact h0.
 - carry m NZ normal_rename.
 - pose proof (m _ B) as h0;cbn [rename_formula] in h0;rewrite queries_ren,ArithmeticTypedSourceApplicationCases.node_rename in h0;exact h0.
 - exact h.
Defined.
Theorem application G P Z (p w:fs) k z v q K (MP:derives G (conditions P)) (MZ:derives G (conditions Z))
 (S0:derives G (Le (syntax_bound P) v)) (N0:derives G (Le (normal_bound P) v)) (BS:derives G (Le (iterate 1356 v) (syntax_bound Z))) (BN:derives G (Le (iterate 1356 v) (normal_bound Z)))
 (D:derives G (data P p (Some k) w)) (U:derives G (typing Z (p 0)(p 1) z (sort (w 16)))) (NZ:derives G (normal Z (p 0) z))
 (M:derives G (ready v q)) (H:derives G (seen v q (p 0)(w 10)(w 11)(w 2)(w 15) z K)):
 derives G (typed Z (p 0)(p 1)(app (node (Some k)(w 0)(w 1))(w 2)) z (w 16)).
Proof.
 pose proof (and_left _ _ _ D) as child;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ child))) as fun0.
 pose proof (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ fun0) as tf.
 pose proof (and_left _ _ _ (and_right _ _ _ D)) as df;pose proof (and_right _ _ _ (and_right _ _ _ D)) as dx.
 pose proof (ArithmeticTypedSourceParallelEntries.selected _ P p w (Some k) MP D) as parts.
 pose proof (and_right _ _ _ H) as next.
 pose proof (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ next) as E.
 pose proof (ArithmeticGreedyLocalPrice.endpoint _ _ _ (and_left _ _ _ E)) as BZ.
 pose proof (height_monotone 1100 1356 ltac:(lia) G v) as slack.
 pose proof (ArithmeticTypedSourceReadbackWindow.accept G P Z Z v q (p 0)(w 11)(w 2) z (w 15) K MP MZ MZ M S0 N0 (transitive _ _ _ _ slack BS)(transitive _ _ _ _ slack BN)
 ltac:(get parts) ltac:(get parts) NZ next) as rec.
 eapply (from_receipt G P Z p w k);[exact MP|exact MZ| |exact D|exact U|exact NZ| |exact rec].
 - apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact MP|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact MZ|apply and_intro]].
   + eapply transitive;[exact S0|eapply transitive;[apply increasing|exact BS]].
   + eapply transitive;[exact N0|eapply transitive;[apply increasing|exact BN]].
 - eapply transitive;[apply enough|exact BN].
   pose (rd:=ArithmeticSourceSubstitutionReadbackPrice.read_field G P).
   assert (dom:derives G (Le (p 1) (normal_bound P))).
   { apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ _ 1 tf). }
   intros [|[|[|[|[|i]]]]];cbn [nth];[| | | |exact BZ|destruct i;apply zero].
   all:eapply transitive;[|eapply transitive;[exact N0|apply increasing]];first [exact (rd _ _ _ _ 0 df)|exact dom|exact (rd _ _ _ _ 3 df)|exact (rd _ _ _ _ 3 dx)].
Qed.
End ArithmeticSourceNeutralEndpoint.
Print Assumptions ArithmeticSourceNeutralEndpoint.from_receipt.
Print Assumptions ArithmeticSourceNeutralEndpoint.application.
