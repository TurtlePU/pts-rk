(** The hit case of finish_descends at the physical Children instruction.
    The post-child paired judgments may end in arbitrary conversions. *)
From Stdlib Require Import List Lia.
From ManuscriptPositiveDescent Require Import Nodes CapRaw Transport.
From ManuscriptPositiveDescent Require HeadGrade TypedCap.
From ManuscriptDegreeDescent Require Import DegreeCaps StayedLambda.
From ManuscriptArithmeticPass Require DegreeProgram PassRows LinkFunction Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticCallSyntax ArithmeticTermTowerBounds
 ArithmeticMaximumFunctionality ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Local Abbreviation paired:=CertificateLabels.paired.
Lemma pay G V D W R0 k s h z(M:derives G(ready V D W R0 k))
 (S:derives G(Le s W))(H:derives G(Le h W))(Z:derives G(Le z W)):derives G(Le(invoke Tree[s;h;z;k])V).
Proof.
 pose(env:=fun i=>nth i[s;h;z;k]Zero).
 pose proof(Workspace.pay G(invoke Tree[Var 0;Var 1;Var 2;Var 3])env W ltac:(vm_compute;lia)
 ltac:(intros [|[|[|[|i]]]];first[exact S|exact H|exact Z|exact(L _ _ _(R _ _ _(R _ _ _ M)))|destruct i;apply zero]))as addr.
 rewrite ArithmeticCallSyntax.invoke_subst in addr;exact(transitive _ _ _ _ addr(R _ _ _(R _ _ _(R _ _ _ M)))).
Qed.
Lemma in_body G V D W R0 k A b tag h head Z (md:derives G(table V W R0 D))(C:derives G(cap V D(lam A b)(lam tag h)head k))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall w,derives J(cap(rn f V)(rn f D)(rn f b)(rn f h)w(rn f k))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(DegreeCaps.inspect _ _ _ _ _ _ _ _ _ _ md C);intros i J f a m F test rec orig.
 pose proof(F 0)as s;pose proof(F 1)as l;cbn [fields nth]in s,l;unfold lam in s,l;rewrite ArithmeticBinaryConstructors.binary_rename in s,l.
 destruct i;cbn [fields nth] in s,l;
 try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact s];discriminate].
 apply(use _ _ m (a 7));exact(Nodes.move _ _ _ _ _ _ _ _ _ _ _ (ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ s)
 (ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ l)(eq_reflexivity _ _)(F 3)(rec 0 _ _ eq_refl)).
Qed.
Lemma plug G V D W R0 k A b tag h u v x y w (M:derives G(ready V D W R0 k))
 (op:derives G(cap V D(lam A b)(lam tag h)w k))(arg:derives G(OperationRows.images true V D W k u v))
 (X:derives G(fact R0(Succ W)Substitute[Zero;u;b;x]))(Y:derives G(fact R0(Succ W)Substitute[Zero;v;h;y])):
 derives G(cap V D x y W k).
Proof.
 eapply(in_body _ _ _ _ _ _ _ _ _ _ _ _ (L _ _ _ M) op);intros J f m z body;rewrite cap_ren.
 pose proof(m _ M)as mm;rewrite ready_ren in mm.
 pose proof(m _ arg)as uu;rewrite OperationRows.images_ren in uu.
 pose proof(m _ X)as xx;pose proof(m _ Y)as yy;rewrite fact_rename in xx,yy.
 exact(substitute _ false _ _ _ _ _ _ _ _ Zero _ _ _ _ mm body(eq_reflexivity _ _) uu xx yy).
Qed.
Theorem descend G V D W R0 P H TV TH LV LH n ctx env k f l u v x y cF cU cY T A B i j rank fh uh z
 (M:derives G(ready V D W R0 k))(pass:derives G(DegreeProgram.table P W R0 H))
 (six:derives G(TypingProgram.model TV R0(Succ W)TH))(labels:derives G(CertificateLabels.model LV LH))
 (F:derives G(paired LV LH TV TH n ctx env cF f l T rank))
 (U:derives G(paired LV LH TV TH n ctx env cU u v A i))
 (Y:derives G(paired LV LH TV TH n ctx env cY x y B j))
 (rankrow:derives G(fact R0(Succ W)Maximum[Succ i;j;rank]))
 (capF:derives G(cap V D f l fh k))(capU:derives G(cap V D u v uh k))
 (hit:derives G(DegreeProgram.link P H(Succ k)f l u v x y(Succ Zero)))
 (headroom:derives G(Le(Succ k)z))(size:derives G(Le z W)):derives G(cap V D x y z k).
Proof.
 eapply(PassRows.inspect _ _ _ _ _ Children _ _ pass hit);intros ins ok op J g a m E guard rec orig.
 destruct(PassRows.same ins(DegreeProgram.compare DegreeProgram.hit))as [->|ne].
 2:{ assert(stay:LinkFunction.kept ins=true)by(destruct ins;try reflexivity;destruct k0;try reflexivity;contradiction).
     destruct(LinkFunction.kept_character ins a op stay)as [_ [_ flag]];pose proof(E 7)as count;rewrite flag in count.
     apply false_elim;exact(imp_elim _ _ _(arithmetic J _ (successor_nonzero Zero))(symmetry _ _ _ count)). }
 pose proof(m _ M)as mm;rewrite ready_ren in mm.
 pose(raw:=L _ _ _(R _ _ _ mm));pose(kW:=L _ _ _(R _ _ _(R _ _ _ mm))).
 pose proof(m _ six)as mt;rewrite TypingViews.model_ren in mt.
 pose proof(m _ labels)as ml;unfold CertificateLabels.model in ml;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename in ml.
 pose proof(m _ F)as fn;pose proof(m _ U)as arg;pose proof(m _ Y)as ret;rewrite TypedCap.paired_ren in fn,arg,ret.
 pose(opr:=TypedCap.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fn(symmetry _ _ _(E 1))(symmetry _ _ _(E 2))).
 assert(nums:derives J(numbers(rn g W)(rn g R0)(a 3)(a 4)(a 8)(a 9)(a 10)))by
 (apply and_intro;[exact(orig 0 _ _ eq_refl)|apply and_intro;[exact(orig 1 _ _ eq_refl)|exact(orig 2 _ _ eq_refl)]]).
 pose(same:=HeadGrade.head_grade _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mt ml raw opr nums).
 assert(degree:derives J(Eq(rn g rank)(Succ(rn g k))))by
 (eapply transitivity;[exact same|eapply transitivity;[exact guard|exact(E 0)]]).
 pose proof(m _ rankrow)as maxrow;rewrite fact_rename in maxrow.
 pose(maxv:=ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ raw maxrow).
 assert(i_bound:derives J(Le(rn g i)(rn g k)))by(apply ArithmeticDiscreteOrder.reflects;eapply right_equality;[exact degree|exact(L _ _ _ maxv)]).
 assert(j_bound:derives J(Le(rn g j)(rn g z)))by(eapply transitive;[eapply right_equality;[exact degree|exact(L _ _ _(R _ _ _ maxv))]|exact(m _ headroom)]).
 pose proof(m _ capF)as co;pose proof(m _ capU)as cu;rewrite cap_ren in co,cu.
 pose(input:=Nodes.move _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _(E 1))(symmetry _ _ _(E 2))(eq_reflexivity _ _)(eq_reflexivity _ _)co).
 pose(sx:=orig 3 _ _ eq_refl);pose(sy:=orig 4 _ _ eq_refl).
 assert(argU:derives J(Le(rn g u)(rn g W)))by(eapply left_equality;[exact(E 3)|exact(Workspace.field _ _ _ _ _ 1 sx)]).
 assert(argV:derives J(Le(rn g v)(rn g W)))by(eapply left_equality;[exact(E 4)|exact(Workspace.field _ _ _ _ _ 1 sy)]).
 assert(img:derives J(OperationRows.images true (rn g V)(rn g D)(rn g W)(rn g k)(rn g u)(rn g v))).
 { apply and_intro. all:eapply TypedCap.rehead;[exact(L _ _ _ mm)|exact raw|exact mt|exact ml|exact arg|exact cu| | ].
   - exact i_bound.
   - exact(pay _ _ _ _ _ _ _ _ _ mm argU argV kW).
   - eapply transitive;[exact i_bound|exact kW].
   - exact(pay _ _ _ _ _ _ _ _ _ mm argU argV (reflexive _ _)). }
 assert(subx:derives J(fact(rn g R0)(Succ(rn g W))Substitute[Zero;rn g u;a 2;rn g x])).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;a 6;a 2;a 11]);exact(eq_reflexivity _ _,(E 3,(eq_reflexivity _ _,(E 5,tt))))||exact sx. }
 assert(suby:derives J(fact(rn g R0)(Succ(rn g W))Substitute[Zero;rn g v;a 5;rn g y])).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;a 7;a 5;a 12]);exact(eq_reflexivity _ _,(E 4,(eq_reflexivity _ _,(E 6,tt))))||exact sy. }
 pose(contractum:=plug _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mm input img subx suby).
 rewrite cap_ren;eapply TypedCap.rehead;[exact(L _ _ _ mm)|exact raw|exact mt|exact ml|exact ret|exact contractum|exact j_bound|].
 exact(pay _ _ _ _ _ _ _ _ _ mm (Workspace.field _ _ _ _ _ 3 subx)(Workspace.field _ _ _ _ _ 3 suby)(m _ size)).
Qed.
Print Assumptions plug.
Print Assumptions descend.
