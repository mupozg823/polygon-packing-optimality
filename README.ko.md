# 더 작아질 수 없는 상자 스물일곱

[공개 빌드: 표의 값 스물일곱 개와 일반 정리 스물일곱 개 모두 독립 커널 둘을 통과함](https://github.com/mupozg823/polygon-packing-optimality/actions/runs/52029526109). [어디까지 확인했나](#어디까지-확인했나)

[English](README.md) · [직접 조각을 움직여 보기](https://mupozg823.github.io/polygon-packing-optimality/)

저자: 박재석. [누가 무엇을 했나](#누가-무엇을-했나)

같은 다각형 *n*개를 겹치지 않게 담는 가장 작은 그릇은 얼마나 작을까? 조각은 마음대로 돌려도 된다. 이 저장소는 그런 문제 스물일곱 개에 정확한 답을 준다.
답은 모두 Lean 4 정리다. 크기 *s*에는 들어가고, 그보다 작은 크기에는 어떤 배치도 들어가지 않는다.

## 결과 하나를 끝까지 따라가 보기

너비가 높이의 두 배인 직사각형에 정팔각형 네 개를 넣는 문제를 보자.

<img alt="가장 작은 2:1 직사각형 속 정팔각형 네 개와 가운데 높이에 놓인 흰 점 세 개" src="docs/figures/octindom4.svg" width="360">

1. **주장.** 한 변이 1인 정팔각형 네 개가 높이 *s*, 너비 2*s*인 직사각형에 들어가는 가장 작은 *s*는 $\dfrac{10+7\sqrt2}{5}$ ≈ 3.979899이다.
   조각은 돌리거나 뒤집어도 되고, 서로 닿거나 벽에 닿아도 된다. 겹치면 안 된다.
2. **그림.** 그 높이에 들어가는 배치를 그렸으므로 *s*로 충분하다. 더 작게는 안 되는 까닭은 흰 점 세 개에 있다. 이 직사각형 안에 조금이라도 여유를 두고 놓인 팔각형은 셋 가운데 하나를 꼭 덮는데, 네 개가 들어가려면 점도 네 개가 있어야 한다.
   [점을 피해 놓아 보기](https://mupozg823.github.io/polygon-packing-optimality/#octindom4) · [증명의 원리](#증명의-원리)
3. **Lean으로 적은 주장.** [`octindom4`](Optima.lean#L83)는 `IsLeast {s : ℝ | Fits 4 octagon (dom s)} ((10+7*√2)/5)`이다. `Fits`, `octagon`, `dom`의 정의도 같은 파일에 있다.
4. **인증서.** [`Pack2/D_octindom4.lean`](Pack2/D_octindom4.lean)에 배치와 점 세 개, 모든 각도와 위치를 나눈 경우의 목록이 있다. 목록을 검사하는 프로그램이 옳다는 것도 [`Pack2/K5.lean`](Pack2/K5.lean)에서 증명한다.
5. **직접 확인.** [Lean 설치 도구](https://lean-lang.org/install)가 있으면 아래 명령이 이 인증서 하나를 검사하고, 증명한 문장과 쓰인 공리를 보여 준다.

   ```sh
   git clone https://github.com/mupozg823/polygon-packing-optimality
   cd polygon-packing-optimality
   lake exe cache get              # 미리 컴파일된 Mathlib
   lake build Pack2.D_octindom4    # 인증서와 검사 프로그램
   printf 'import Pack2.D_octindom4\n#check @Packing.D_octindom4.main\n#print axioms Packing.D_octindom4.main\n' | lake env lean --stdin
   ```

아래 표에는 스물일곱 개 모두에 같은 링크가 있다. 다른 문제를 확인하려면 `lake build` 뒤에 그 인증서의 경로를 적되, 빗금은 점으로 바꾸고 `.lean`은 뺀다.

## 결과

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/gallery-dark.svg">
  <img alt="가장 작은 그릇 스물일곱 개와 배치, 그리고 증명에 쓴 무게 점" src="docs/figures/gallery-light.svg">
</picture>

정다각형의 한 변은 1, 도미노는 1 × 2, L 트로미노는 단위 정사각형 셋이다. 조각은 뒤집어도 된다. 여기 나오는 조각은 모두 뒤집은 모양이 원래와 같아서 결과는 달라지지 않는다. 그림의 흰 점이 증명에 쓰는 점이다.

<!-- table -->
### 2:1 직사각형

*s*는 짧은 변이다.

| 조각 | 가장 작은 *s*(정확한 값) | 소수 | 배치를 찾은 사람 | Lean 정리와 인증서 |
|---|---|---|---|---|
| [정팔각형 3개](https://erich-friedman.github.io/packing/octindom/) | $\dfrac{3+\sqrt2+(2+\sqrt2)\sqrt{2-\sqrt2}}{2}$ | 3.513670 | Aapo Lipponen, July 2026 | [`octindom3`](Optima.lean#L82), [인증서](Pack2/D_octindom3.lean) |
| [정팔각형 4개](https://erich-friedman.github.io/packing/octindom/) | $\dfrac{10+7\sqrt2}{5}$ | 3.979899 | Aapo Lipponen, July 2026 | [`octindom4`](Optima.lean#L83), [인증서](Pack2/D_octindom4.lean) |
| [정팔각형 5개](https://erich-friedman.github.io/packing/octindom/) | $\dfrac{13+9\sqrt2}{6}$ | 4.287987 | Jonathan Viquerat, May 2026 | [`octindom5`](Optima.lean#L84), [인증서](Pack2/D_octindom5.lean) |
| [정팔각형 6개](https://erich-friedman.github.io/packing/octindom/) | $\dfrac{16+11\sqrt2}{7}$ | 4.508050 | Jonathan Viquerat, May 2026 | [`octindom6`](Optima.lean#L85), [인증서](Pack2/D_octindom6.lean) |
| [정육각형 3개](https://erich-friedman.github.io/packing/hexindom/) | $6-2\sqrt3$ | 2.535898 | Jonathan Viquerat, April 2026 | [`hexindom3`](Optima.lean#L88), [인증서](Pack2/D_hexindom3.lean) |
| [정육각형 4개](https://erich-friedman.github.io/packing/hexindom/) | $22-11\sqrt3$ | 2.947441 | Jonathan Viquerat, April 2026 | [`hexindom4`](Optima.lean#L89), [인증서](Pack2/D_hexindom4.lean) |
| [정육각형 6개](https://erich-friedman.github.io/packing/hexindom/) | $\dfrac{315-42\sqrt3}{71}$ | 3.412026 | Jonathan Viquerat, April 2026 | [`hexindom6`](Optima.lean#L90), [인증서](Pack2/D_hexindom6.lean) |
| [정오각형 4개](https://erich-friedman.github.io/packing/penindom/) | $\dfrac{(723+363\sqrt5)\sqrt{10-2\sqrt5}-1220-236\sqrt5}{796}$ | 2.337396 | Jonathan Viquerat, May 2026 | [`penindom4`](Optima.lean#L92), [인증서](Pack2/D_penindom4.lean) |
| [정오각형 5개](https://erich-friedman.github.io/packing/penindom/) | $\dfrac{(54+32\sqrt5)\sqrt{10-2\sqrt5}-105-\sqrt5}{76}$ | 2.473151 | Jonathan Viquerat, May 2026 | [`penindom5`](Optima.lean#L93), [인증서](Pack2/D_penindom5.lean) |

### 정사각형 셋으로 된 L

*s*는 정사각형 하나의 변이다.

| 조각 | 가장 작은 *s*(정확한 값) | 소수 | 배치를 찾은 사람 | Lean 정리와 인증서 |
|---|---|---|---|---|
| [정팔각형 4개](https://erich-friedman.github.io/packing/octinL/) | $\dfrac{6+5\sqrt2}{4}$ | 3.267767 | Jonathan Viquerat, June 2026 | [`octinl4`](Optima.lean#L78), [인증서](PackAudit/C_octinl4.lean) |
| [정팔각형 5개](https://erich-friedman.github.io/packing/octinL/) | $\dfrac{5+4\sqrt2}{3}$ | 3.552285 | Jonathan Viquerat, June 2026 | [`octinl5`](Optima.lean#L79), [인증서](PackAudit/C_octinl5.lean) |
| [정팔각형 6개](https://erich-friedman.github.io/packing/octinL/) | $2+\dfrac{4\sqrt2}{3}$ | 3.885618 | Jonathan Viquerat, June 2026 | [`octinl6`](Optima.lean#L80), [인증서](PackAudit/C_octinl6.lean) |
| [정팔각형 7개](https://erich-friedman.github.io/packing/octinL/) | $2+\dfrac{3\sqrt2}{2}$ | 4.121320 | Jonathan Viquerat, June 2026 | [`octinl7`](Optima.lean#L81), [인증서](PackAudit/C_octinl7.lean) |
| [정육각형 5개](https://erich-friedman.github.io/packing/hexinL/) | $\dfrac{3\sqrt3}{2}$ | 2.598076 | Jonathan Viquerat, June 2026 | [`hexinl5`](Optima.lean#L91), [인증서](PackAudit/C_hexinl5.lean) |

### 정사각형

*s*는 변의 길이다.

| 조각 | 가장 작은 *s*(정확한 값) | 소수 | 배치를 찾은 사람 | Lean 정리와 인증서 |
|---|---|---|---|---|
| [정육각형 3개](https://erich-friedman.github.io/packing/hexinsqu/) | $\dfrac{54-9\sqrt3}{11}$ | 3.491958 | Maurizio Morandi, March 2026 | [`hexinsqu3`](Optima.lean#L97), [인증서](Pack2/D_hexinsqu3.lean) |
| [정육각형 4개](https://erich-friedman.github.io/packing/hexinsqu/) | $\dfrac{7\sqrt2-\sqrt6}{2}$ | 3.725003 | Maurizio Morandi, March 2026 | [`hexinsqu4`](Optima.lean#L98), [인증서](Pack2/D_hexinsqu4.lean) |
| [정육각형 5개](https://erich-friedman.github.io/packing/hexinsqu/) | $\dfrac{21-7\sqrt3}{2}$ | 4.437822 | Maurizio Morandi, March 2026 | [`hexinsqu5`](Optima.lean#L99), [인증서](Pack2/D_hexinsqu5.lean) |
| [L 트로미노 3개](https://erich-friedman.github.io/packing/linsqu/) | $\dfrac{3+3\sqrt2}{2}$ | 3.621320 | Serhiy Grabarchuk, July 2005 | [`linsqu3`](Optima.lean#L96), [인증서](Pack2/D_linsqu3.lean) |

### 정육각형과 정팔각형

*s*는 그릇의 변이다.

| 조각 | 그릇 | 가장 작은 *s*(정확한 값) | 소수 | 배치를 찾은 사람 | Lean 정리와 인증서 |
|---|---|---|---|---|---|
| [정육각형 5개](https://erich-friedman.github.io/packing/hexinhex/) | 정육각형 | $\dfrac{8}{3}$ | 2.666667 | Erich Friedman, March 2015 | [`hexinhex5`](Optima.lean#L100), [인증서](Pack2/D_hexinhex5.lean) |
| [정팔각형 4개](https://erich-friedman.github.io/packing/octinhex/) | 정육각형 | $\dfrac{33+24\sqrt2-16\sqrt3-12\sqrt6}{3}$ | 3.278145 | Mohamed Metwalli, June 2026 | [`octinhex4`](Optima.lean#L102), [인증서](Pack2/D_octinhex4.lean) |
| [정육각형 4개](https://erich-friedman.github.io/packing/hexinoct/) | 정팔각형 | $\dfrac{(22-\sqrt2-8\sqrt3+\sqrt6)\sqrt{2-\sqrt2}}{4}$ | 1.756301 | Jonathan Viquerat, May 2026 | [`hexinoct4`](Optima.lean#L101), [인증서](Pack2/D_hexinoct4.lean) |
| [정팔각형 3개](https://erich-friedman.github.io/packing/octinoct/) | 정팔각형 | $5-2\sqrt2$ | 2.171573 | Ignacio Vallejo, March 2026 | [`octinoct3`](Optima.lean#L87), [인증서](Pack2/D_octinoct3.lean) |

### 삼각형

*s*는 변의 길이다. 직각이등변삼각형에서는 길이가 같은 두 변 가운데 하나다.

| 조각 | 그릇 | 가장 작은 *s*(정확한 값) | 소수 | 배치를 찾은 사람 | Lean 정리와 인증서 |
|---|---|---|---|---|---|
| [정팔각형 4개](https://erich-friedman.github.io/packing/octintri/) | 정삼각형 | $\dfrac{11\sqrt3+7\sqrt6-3\sqrt2-6}{3}$ | 8.652115 | Jonathan Viquerat, May 2026 | [`octintri4`](Optima.lean#L103), [인증서](Pack2/D_octintri4.lean) |
| [정팔각형 5개](https://erich-friedman.github.io/packing/octintan/) | 직각이등변삼각형 | $\dfrac{9+6\sqrt2}{2}$ | 8.742641 | Jonathan Viquerat, May 2026 | [`octintan5`](Optima.lean#L86), [인증서](Pack2/D_octintan5.lean) |
| [정오각형 4개](https://erich-friedman.github.io/packing/penintan/) | 직각이등변삼각형 | $\dfrac{3\sqrt5-11+(3+3\sqrt5)\sqrt{10-2\sqrt5}}{4}$ | 4.633390 | Jonathan Viquerat, May 2026 | [`penintan4`](Optima.lean#L104), [인증서](Pack2/D_penintan4.lean) |
| [도미노 4개](https://erich-friedman.github.io/packing/domintan/) | 직각이등변삼각형 | $2+2\sqrt2$ | 4.828427 | Erich Friedman, May 2026. 같은 값이 [단위 정사각형 8개](https://erich-friedman.github.io/packing/squintan/) 배치로 먼저 실려 있었다: Erich Friedman, March 2005 | [`domintan4`](Optima.lean#L94), [인증서](PackAudit/C_domintan4.lean) |
| [도미노 5개](https://erich-friedman.github.io/packing/domintri/) | 정삼각형 | $2+2\sqrt3$ | 5.464102 | Jonathan Viquerat, April 2026. 같은 값이 [단위 정사각형 10개](https://erich-friedman.github.io/packing/squintri/) 배치로 먼저 실려 있었다: Erich Friedman, 1997 | [`domintri5`](Optima.lean#L95), [인증서](Pack2/D_domintri5.lean) |
<!-- /table -->

배치는 표에 적힌 사람들이 찾았고 [Erich Friedman의 Packing Center](https://erich-friedman.github.io/packing/)에 실려 있다. 이 저장소가 더한 것은 그보다 작게는 안 된다는 증명이다.

## 일반 정리

[`Theory.lean`](Theory.lean)은 조각과 그릇을 하나로 정하지 않은 정리를 증명한다. 말로 푼 설명과 짧은 증명은 [`THEORY.md`](THEORY.md)에 있다(영어).

- **두 조각.** 그릇이 한 점에 대해 대칭이면, 볼록한 조각 두 개가 들어간다는 말은 조각 하나가 그 점을 내부에 두지 않고 들어간다는 말과 같다. 뒤집은 것도 같은 조각으로 치면 몇 차원에서든 성립한다. Lean: [`two_pieces`](Theory.lean#L28)
- **원판 속 직사각형 두 개.** 0 < *b* ≤ *a*이면 *a* × *b* 직사각형 두 개를 담는 가장 작은 원판의 반지름은 √((*a*/2)² + *b*²)이다. Lean: [`two_rectangles_in_disc`](Theory.lean#L141)
- **직사각형 속 정팔각형, 몇 개든.** 높이 *H*가 11/3 이상 (5 + 3√2)/2 이하이면 정팔각형 *n* ≥ 1개의 가장 작은 너비는 (*n* − 1)(3 + 2√2 − *H*) + 1 + √2이다. 인증서를 쓰지 않으며, 표의 2:1 직사각형 속 4·5·6개가 여기서도 나온다. Lean: [`octagons_in_rectangle`](Theory.lean#L246), [`octagons_in_domino`](Theory.lean#L254)
- **직사각형 속 정육각형, 몇 개든.** 같은 꼴의 식이 두 개다. *H*가 5√3 − 6 이상 7√3/4 이하이고 *n* ≥ 2이면 (*n* − 1)(3 − *H*/√3) + 2이고, (12 − 3√3)/2 이상 2√3 미만이고 *n* ≥ 1이면 √3((*n* − 1)(4 − *H*) + 1)이다. 표의 2:1 직사각형 속 4개와 6개가 여기서도 나온다. Lean: [`hexagons_in_rectangle`](Theory.lean#L262), [`hexagons_in_higher_rectangle`](Theory.lean#L267), [`hexagons_in_domino`](Theory.lean#L271)
- **정육각형 두 개.** *n* = 2이면 두 식은 5 − *H*/√3과 √3(5 − *H*)이고, 식이 맞는 높이를 모두 안다. 첫 식이 가장 작은 너비인 높이는 정확히 5√3 − 6 ≤ *H* ≤ 7√3/4와 외딴 두 높이 √3, 5√3 − 3이다. 둘째 식은 정확히 13/4 ≤ *H* < 2√3과 외딴 높이 4이다. 위의 범위보다 길다. 두 구간 모두 더 넓힐 수 없다. [웹에서 보기](https://mupozg823.github.io/polygon-packing-optimality/#pairs). Lean: [`two_flat_hexagons`](Theory.lean#L306), [`two_hexagons_on_corner`](Theory.lean#L311), [`two_hexagon_intervals`](Theory.lean#L314), [`two_hexagons_outside`](Theory.lean#L320)
- **정육각형 세 개 이상.** *n* ≥ 3이면 위의 첫 식은 높이 5√3 − 6부터 15√3/8까지 성립한다. 그보다 높고 13/4 이하이면 첫 조각과 마지막 조각을 조금 돌린 지그재그가 가장 좁다. 이것으로 2:1 직사각형 속 5개도 풀린다. 가장 작은 높이는 각도의 식 하나가 갖는 최솟값이고 3.2487102와 3.2487103 사이에 있다. 이 배치는 Yanis Gomes가 찾았다(2026년 10월). Lean: [`flat_hexagons_end`](Theory.lean#L293), [`hexagons_with_turned_ends`](Theory.lean#L289), [`five_hexagons_in_domino`](Theory.lean#L301)
- **직사각형 속 정오각형, 몇 개든.** φ를 황금비라 하자. *H*가 √5φ²/(1 + tan 54°) ≈ 2.463 이상 φ³ sin 36° ≈ 2.490 이하이고 *n* ≥ 2이면 가장 작은 너비는 (*n* − 1)(φ³ − *H* tan 54°) + φ이다. *n* ≥ 3이면 높이 2.26부터 φ³ sin 36°까지 성립한다. 표의 2:1 직사각형 속 4개와 5개가 여기서도 나온다. Lean: [`pentagons_in_rectangle`](Theory.lean#L327), [`three_pentagons_in_rectangle`](Theory.lean#L331), [`pentagons_in_domino`](Theory.lean#L335)
- **정오각형 두 개.** 한 변이 1인 정오각형 두 개를 담는 가장 작은 정육각형의 변은 √(5 + 2√5)/2 ≈ 1.538842이고, 가장 작은 정팔각형의 변은 √(2 − √2)·√(5 + 2√5)/2 ≈ 1.177778이다. 둘 다 조각의 가장 좁은 폭으로 얻는 하계에서 나온다. Lean: [`two_pieces_strip`](Theory.lean#L372), [`two_pentagons_in_hexagon`](Theory.lean#L377), [`two_pentagons_in_octagon`](Theory.lean#L387)
- **무게 점으로 안 되는 경우.** 그릇 안에 여유 있게 놓인 조각이 *m*개 있고 어느 점도 그 가운데 *k* ≥ 1개보다 많이 들지 않는다고 하자. *m* ≥ *nk*이면 아래에서 쓰는 두 가지, 곧 총무게가 *n*보다 작다는 것과 여유 있는 조각마다 무게 1 이상을 덮는다는 것을 함께 만족하는 점과 무게는 없다. 두 가지 말고 다른 것을 더 쓰는 증명까지 막는 것은 아니다. Lean: [`no_weight_proof`](Theory.lean#L104)

몇 개든 되는 줄 배치는 Lean에서 자연수 *n*을 모두 쓸 수 있도록 조각 수를 *n* + 1, *n* + 2, *n* + 3으로 적었다. 일부 줄 배치에는 볼록한 조각에 대한 충분조건 [`chain_exact`](Theory.lean#L235)을 쓸 수 있다. 이 조건은 조각 수와 무관하므로, 두 개에서도 식이 맞는 높이에서만 성립할 수 있다. 높이 3.2에서 정육각형의 첫 식은 세 개에는 맞고 두 개에는 맞지 않는다. 세 개 이상의 더 긴 범위는 정육각형과 정오각형 모두 이웃한 두 조각을 함께 보아 증명한다.

### 증명한 것과 아닌 것

| | |
|---|---|
| **Lean으로 증명한 것** | 표의 가장 작은 크기 스물일곱 개와 `Theory.lean`의 정리 스물일곱 개. 조각이 몇 개든 쓰는 식은 함께 적은 높이에서만 증명했다. |
| **셈으로만 확인한 것** | `THEORY.md` [5절의 마지막 표](THEORY.md#5-one-row-of-points-an-exact-value-for-every-number-of-pieces)에 있는 정육각형, 정팔각형, 정십각형, 정십이각형 줄. 같은 표의 정사각형 줄은 다른 사람의 Lean 정리와 맞고, 출처를 그 글에 적었다. 같은 절에서 정팔각형을 높이 3.657에, 정오각형을 2.26보다 낮은 높이에 넣어 본 탐색. [2절](THEORY.md#2-two-pieces)의 일반적인 두 조각 배치가 들어간다는 것(위의 정오각형 두 경우는 빼고). 소개 쪽의 각도 곡선, 색칠한 지도, 가장 가벼운 자리. |
| **말로 증명하고 Python 프로그램으로 확인한 것** | [정오각형 다섯 개](#정사각형-속-정오각형-다섯-개)를 담는 가장 작은 정사각형. |
| **반올림한 것** | ≈ 뒤와 「소수」 칸의 수. 정리는 정확한 식에 대한 것이다. |
| **여기에 증명이 없는 것** | 2:1 직사각형 속 정팔각형 7개 이상. 위에 적은 범위 밖의 높이(표에 있는 줄은 빼고). |
| **다른 사람이 찾은 것** | 배치, 곧 표에 적힌 크기. 여기서 더한 것은 그보다 작게는 안 된다는 증명이다. |

## 정사각형 속 정오각형 다섯 개

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/five-pentagons-ko-dark.svg">
  <img alt="그림 세 칸: 정오각형 다섯 개의 배치, 중심이 있을 칸, 가운데 중심의 모든 자리를 막는 네 구역" src="docs/figures/five-pentagons-ko-light.svg">
</picture>

셋째 그림은 최소보다 1% 작은 정사각형에서 노란 칸을 키운 것이고, 가운데 조각의 각도는 하나로 정했다. 네 구역은 구석마다 막는 가운데 중심의 자리이고, 합치면 칸을 모두 덮는다. 증명은 모든 각도를 다룬다.

한 변이 1인 정오각형 다섯 개를 담는 가장 작은 정사각형의 변은

$$S=\frac{29+15\sqrt5}{4}-(6+3\sqrt5)\cos18^\circ\approx3.549034755$$

이다. **이 증명은 Lean 증명이 아니고** `nanoda`로 검사하지도 않았다. 말로 쓴 논증이고, 유한한 경우는 Python 프로그램이 정확한 산술로 확인한다. 위 표의 스물일곱 값에도 들지 않는다.

- **먼저 알려진 것:** 다섯 개가 들어간다는 사실. Jonathan Viquerat이 2026년 4월에 찾은 배치가 [Friedman의 목록](https://erich-friedman.github.io/packing/peninsqu/) 5번에 3.54903+로 실려 있다. [MinMax Arena P86, *n* = 5](https://minmaxarena.com/en/problems/pentagons-in-square/p86-n5-v1)에 2026년 12월 27일 현재 실린 답안은 근호로 적은 좌표이고 *S*를 정확히 이룬다. 그 식을 누가 언제 처음 올렸는지는 모른다. 우리가 그린 배치는 Friedman 목록의 그림과 맞지만, 그 목록에는 대조할 좌표가 없다.
- **여기서 더한 것:** 위치와 다섯 조각의 회전을 저마다 마음대로 골라도 더 작은 정사각형에는 들어가지 않는다는 증명.
- **주장하지 않는 것:** 가장 먼저 나온 증명이라는 것. 2026년 12월 27일까지 찾아본 곳에서는 앞선 증명을 찾지 못했다. [Berthold 등](https://arxiv.org/abs/2605.04850)은 부동소수로 셈하는 프로그램으로 작은 경우 몇 개를 풀었다고 적었는데, 어느 경우인지는 적지 않았다.

[증명 읽기](five-pentagons/proof.md)([영어](PENTAGONS.md)) · [자료 안내](five-pentagons/README.md) · [웹에서 움직여 보기](https://mupozg823.github.io/polygon-packing-optimality/#five). Python 3.10 이상만 있으면 몇 초 안에 다시 확인할 수 있다.

```sh
cd five-pentagons
sha256sum -c SHA256SUMS      # macOS에서는 shasum -a 256 -c SHA256SUMS
python3 -IBS verify.py       # 마지막 줄이 PASS로 시작해야 한다
```

## 논문

「합동인 조각 둘에서 여섯을 담는 가장 작은 그릇의 정확한 크기」, 박재석: [한국어 PDF](paper/packing-optimality-ko.pdf), [영어 PDF](paper/packing-optimality-en.pdf).

- 2026년 12월 26일 초안이고 외부 심사를 받지 않았다.
- 표에는 Lean 증명이 없는 문제도 있다. 문제마다 무엇이 근거인지는 표의 근거 칸에 있다.
- 그 뒤 저장소에 더해진 것이 있다. 지금 무엇이 공개되어 있는지는 논문이 아니라 이 README가 최신이다. [초안 안내](paper/README.md)

## 증명의 원리

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/steps-ko-dark.svg">
  <img alt="2:1 직사각형 속 팔각형 4개로 본 증명의 세 장면" src="docs/figures/steps-ko-light.svg">
</picture>

첫 장면은 가정이다. 있을 수 없는 배치라서 그림에서는 조각이 겹친다. [소개 쪽](https://mupozg823.github.io/polygon-packing-optimality/#why)에서는 문제마다 이 장면을 넘겨 보고, 조각을 모두 직접 넣어 볼 수 있다.

그림의 흰 점에는 무게가 있다. 스물일곱 문제 가운데 스물세 문제는 아래 두 가지로 끝난다. 나머지 네 문제에는 한 단계가 더 있고, 이 절의 끝에 적었다.

1. 크기 *s*인 그릇 안에 조금이라도 여유를 두고 놓인 조각은 어디에 어떤 각도로 있어도 무게 합 1 이상의 점을 덮는다. 여유가 있다는 말은 조각을 제 중심에서 살짝 키워도 그릇 안에 든다는 뜻이다. 벽에 닿은 조각에는 여유가 없다.
2. 모든 점의 무게 합은 *n*보다 작다.

더 작은 그릇에 *n*개가 들어간다고 하자. 그릇이 크기 *s*가 되도록 그림 전체를 키운다. 이제 조각은 저마다 조금 크고, 제 중심 둘레에 원래 크기의 조각을 품는다. 품은 조각은 여유가 있으므로 무게 1 이상을 덮고, 통째로 큰 조각의 속에 든다. 큰 조각끼리 겹치지 않으므로 무게 합은 *n* 이상이어야 한다. 둘째 사실과 어긋난다.

큰 조각이 원래 크기의 조각을 속에 품는다는 말은, 키우는 중심이 조각의 내부에 있으면 볼록한 조각에서 늘 맞다. L 트로미노는 볼록하지 않다. 그래도 꺾인 칸의 중심에서 줄이면 줄인 모양이 원래 모양의 내부에 들고, 필요한 것은 그것뿐이다. 이 경우는 [`Pack2/KL.lean`](Pack2/KL.lean)이 따로 증명한다.

여섯 문제에서는 점이 *n* − 1개뿐이고 어느 조각이든 하나는 덮는다. 비둘기집 원리 그대로다.

네 문제는 한 단계가 더 있다: [정사각형 속 육각형 4개](Pack2/D_hexinsqu4.lean), [팔각형 속 육각형 4개](Pack2/D_hexinoct4.lean), [육각형 속 팔각형 4개](Pack2/D_octinhex4.lean), [정삼각형 속 팔각형 4개](Pack2/D_octintri4.lean). 위의 두 가지만으로 끝나는 무게를 찾지 못했다. 여기서는 여유가 있는 조각도 1보다 가벼운 무게를 덮을 수 있다. 다만 그때는 중심과 각도가 몇 개의 작은 구역 안에 있고, 그래도 *w* 이상은 덮는다(*w* < 1). 모든 점의 무게 합은 1 + 3*w*보다 작다. 네 조각 가운데 하나라도 구역 밖에 있으면 넷이 1 + 3*w* 이상을 덮어야 하므로, 넷은 모두 구역 안에 있다. 그다음 구역을 고르는 모든 경우를 Lean이 더 작은 칸으로 나누어, 칸마다 두 조각이 겹치거나 한 조각이 그릇을 벗어남을 확인한다. [소개 쪽](https://mupozg823.github.io/polygon-packing-optimality/#hexinoct4)에서 구역을 볼 수 있다.

## 직접 확인하기

[Lean 설치 도구](https://lean-lang.org/install)가 필요하다.

```sh
git clone https://github.com/mupozg823/polygon-packing-optimality
cd polygon-packing-optimality
lake exe cache get
lake build                          # 표의 값과 일반 정리 모두, GitHub의 기기 한 대로 15시간쯤
tools/second_kernel.sh octindom4    # 정리 하나를 다른 커널로 다시
python3 tools/check_numbers.py      # 간단한 수치 시험(numpy 필요)
```

그림과 소개 쪽의 수는 Lean 파일에서 읽는다. 다시 만드는 명령은 이렇다.

```sh
python3 tools/angles.py && python3 tools/figures.py && python3 tools/pages.py
```

`nanoda`는 [`lean-toolchain`](lean-toolchain)에 적힌 Lean에 함께 들어 있어 따로 설치하지 않는다. 디스크는 11GB쯤 필요하고, 인증서를 컴파일할 때 프로세스 하나가 메모리를 7GB까지 쓴다. 문제마다 걸리는 시간은 [`data/costs.csv`](data/costs.csv)에 있다.

표의 값을 확인할 때 사람이 읽을 파일은 [`Optima.lean`](Optima.lean) 하나다. 정의와 가장 작은 크기 스물일곱 개가 모두 들어 있다. 일반 정리 스물일곱 개는 [`Theory.lean`](Theory.lean)에 있다.

## 어디까지 확인했나

- Lean은 증명을 만든 기기와 GitHub의 기기에서 표의 값 스물일곱 개와 `Theory.lean`의 일반 정리 스물일곱 개를 모두 받아들였다([공개 실행 52029526109](https://github.com/mupozg823/polygon-packing-optimality/actions/runs/52029526109), 커밋 `aceef88`, 75/75 작업 통과; `aceef88` 이후 Lean 파일 변경 없음). 표준 공리 셋만 쓰고 `sorry`와 `native_decide`는 없다.
- Rust로 따로 만든 검사기 `nanoda`도 같은 [공개 실행 52029526109](https://github.com/mupozg823/polygon-packing-optimality/actions/runs/52029526109)에서 `Optima.lean`의 스물일곱 값과 `Theory.lean`의 일반 정리 스물일곱 개를 모두 받아들였다. 정리마다 걸린 시간과 파일 크기는 앞선 [공개 실행 51856146953](https://github.com/mupozg823/polygon-packing-optimality/actions/runs/51856146953)에서 읽어 [`data/costs.csv`](data/costs.csv)에 적었다.
- [`Theory.lean`](Theory.lean)의 일반 정리 스물일곱 개 전체(기존 14개와 이후 추가한 13개: `hexagons_with_turned_ends`, `flat_hexagons_end`, `five_hexagons_in_domino`, `pentagons_in_rectangle`, `three_pentagons_in_rectangle`, `pentagons_in_domino`, `two_pieces_strip`, `two_pentagons_in_hexagon`, `two_pentagons_in_octagon`, `two_flat_hexagons`, `two_hexagons_on_corner`, `two_hexagon_intervals`, `two_hexagons_outside`) 모두 [공개 실행 52029526109](https://github.com/mupozg823/polygon-packing-optimality/actions/runs/52029526109)에서 Lean과 `nanoda` 두 커널을 표준 공리 셋만으로 통과했다. 말로 푼 설명은 [`THEORY.md`](THEORY.md)에 있다.
- 로컬 확인을 다시 하려면 `lake build Theory`를 돌린 뒤 `tools/second_kernel.sh Theory.flat_hexagons_end`를 돌린다. `Theory.lean`의 다른 정리도 이름 앞에 `Theory.`를 붙여 넣는다.
- 간단한 수치 시험도 했다. 스물일곱 개 모두에서 배치, 변의 길이, 무작위로 놓은 조각이 정리 문장과 맞았다. 문장이 뜻대로 적혔는지 보는 시험이고 증명은 아니다.
- 2026년 12월 27일에 다른 AI 모델 둘(GPT, Gemini)이 서로의 결과를 보지 않고 정리 문장, 그림 자료, 설명 글을 대조했다. 정리 문장과 자료에서는 흠을 찾지 못했다. 설명 글에서는 잘못을 찾았고 고쳤다. 이 대조는 증명도 외부 심사도 아니다.
- 정사각형 속 정오각형 다섯 개는 Python 검산기가 로컬 기기에서 `PASS`로 끝났고(2026년 12월 27일), 파일이 바뀔 때마다 [공개 실행](https://github.com/mupozg823/polygon-packing-optimality/actions/workflows/five-pentagons.yml)에서 다시 돈다. 증명을 쓰지 않은 AI 에이전트가 단계를 다시 유도해 보았고 구멍을 찾지 못했다. Lean과 `nanoda`는 이 증명을 검사하지 않았다.
- 외부 수학자의 심사는 아직 받지 않았다.
- 조사일인 2026년 12월 26일 기준으로 이 스물일곱 값의 앞선 증명을 찾지 못했다. 다만 [Berthold 등(2026)](https://arxiv.org/abs/2605.04850)은 부동소수로 셈하는 전역 최적화 프로그램이 정삼각형부터 정칠각형까지의 조각과 그릇에서 조각 1~2개, 그리고 5개 이하의 몇 경우에 최적성을 보였다고 적었다. 어느 경우인지는 적지 않았다. `hexinsqu3`, `hexinsqu4`, `hexinsqu5`, `hexinhex5`가 그 안에 있을 수 있다. 찾아본 곳은 Packing Center, GitHub, arXiv, Zenodo, Crossref, zbMATH 일부, Stack Exchange, MinMax Arena다. MathSciNet, 종이책, 퍼즐 잡지, Lean Zulip은 보지 못했다. 앞선 증명을 알고 있다면 이슈로 알려 달라. 출처를 적겠다.
- 목록의 소수와 다른 줄이 하나 있다. Packing Center는 `penintan4`를 4.63338+로 적었고, 정확한 최솟값은 약 4.6333900809이다. 차이는 0.0000001만큼 작을 수 있다. 까닭은 모른다.
- 피할 수 없는 점을 쓰는 방법은 정사각형 문제에서 오래 쓰인 것으로, 여기서 만든 것이 아니다. Friedman의 개관 논문 *Packing Unit Squares in Squares*(DS7)와 그 참고 문헌(Stromquist 2003, Nagamochi 2005 등)에 있다.
- 무게를 주는 방법도 앞선 연구에 있다. Nagamochi(2005)는 점, 선분, 넓이에 점수를 주었다. 2026년 8월에 [Burns](https://sam-burns.com/posts/proposing-better-lower-bound-for-n17-square-packing/)가 정사각형 17개에 무게를 준 점을 썼고, [Massaccesi](https://gus-massa.blogspot.com/2026/08/linear-programing-for-square-packing.html)는 무게를 선형계획으로 구했다. [Esummins/packing](https://github.com/Esummins/packing), [evand/square-packing](https://github.com/evand/square-packing), [jlevy/squares](https://github.com/jlevy/squares)는 정사각형 11개나 12개에 무게를 준 점을 쓴다.
- 비슷한 문제를 Lean으로 증명한 작업으로 [wand125/square-packing](https://github.com/wand125/square-packing), [chelokot/square-packing-archive](https://github.com/chelokot/square-packing-archive), [PolyPack](https://github.com/sinkomr/PolyPack)이 있다. PolyPack은 정사각형 안의 정팔각형 2개와 5개 등을 증명한다.
- 일반 정리도 새롭다고 하지 않는다. 두 조각 정리와 같은 동치는 2026년 11월에 다른 사람들이 먼저 적었고, 원판 속 단위 정사각형 2개는 [Lean 증명](https://github.com/vltanh/lean4-squares-in-circles)이 이미 있다. 출처는 [`THEORY.md`](THEORY.md)에 있다.

표에는 같은 기준(정확한 값의 Lean 정리)에 이른 결과를 차례로 더한다.

## 누가 무엇을 했나

- **박재석**(저자)이 문제를 고르고 연구 방향과 검증 기준을 정했으며 작업을 지시했다.
- **AI 에이전트(Claude)** 가 그 지시에 따라 탐색 프로그램, Lean 코드, 글을 썼다.
- **다른 두 모델(GPT, Gemini)** 에게는 주장의 결함을 찾게 했다.
- **배치**는 표에 적힌 사람들이 찾았고 [Erich Friedman의 Packing Center](https://erich-friedman.github.io/packing/)에 실려 있다. 우리가 찾은 것이 아니다.

라이선스는 [Apache 2.0](LICENSE)이고 코드에만 해당한다. `paper/`의 두 PDF는 제외한다. 인용 정보는 [`CITATION.cff`](CITATION.cff)에 있다.
