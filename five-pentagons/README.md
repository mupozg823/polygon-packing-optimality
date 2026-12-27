# 단위 정오각형 다섯 개를 담는 최소 정사각형

박재석 · 전역 하계 연구와 검산 자료

![증명 좌표에서 그린 정오각형 다섯 개](pentagons.svg)

정오각형의 한 변이 1이고, 중심과 회전각을 각자 자유롭게 고른다. 서로 닿을 수 있지만 내부는 겹칠 수 없다. 최소 정사각형의 한 변은

**S = (29+15√5)/4 − (6+3√5) cos 18° = 3.549034755212990437…**

이다. 기존의 정확한 좌표는 한 변 S에 들어감을 보인다. 여기서 제시하는 기여는 **S보다 작은 상자를 모든 배치에 대해 배제하는 컴퓨터 보조 하계**다. 배치 발견이나 정확식의 우선권, 신기록, 최적 배치의 유일성을 주장하지 않는다.

## 출처와 확인 범위

- [Erich’s Packing Center 5번](https://erich-friedman.github.io/packing/peninsqu/)과 [2026년 4월 변경 기록](https://github.com/erich-friedman/erich-friedman.github.io/commit/20ed9dc04614db5435623ab472fd4568929a3d1f)은 Jonathan Viquerat의 배치와 3.54903+를 싣는다. 그림과 방향·윤곽이 맞지만 원래 좌표의 정확한 동일성은 알 수 없다. 표시값보다 개선했다고 해석하지 않는다.
- [MinMax Arena P86, n=5의 현행 답안](https://minmaxarena.com/en/problems/pentagons-in-square/p86-n5-v1)은 **근호로 정확히 달성**한다. 2026년 12월 27일 열람했다. [기록 18593](https://minmaxarena.com/en/problems/pentagons-in-square/p86-n5-v1?record=18593#record-18593)의 2026년 12월 24일 05:55:21.851 UTC는 표시 점수가 3.549034761에서 3.549034756으로 바뀐 시각이다. 기록 계정은 59.27%이고 사이트상 원구성 표시는 joegun이다. [11552](https://minmaxarena.com/en/problems/pentagons-in-square/p86-n5-v1?record=11552#record-11552)와 18593 주소가 같은 현행 답안을 반환해 근호식의 최초 게시일과 작성자는 특정하지 못했다.
- [Berthold 외 논문 §6.2](https://arxiv.org/pdf/2605.04850v2#page=20)와 [부록 (4,5,5)](https://github.com/DominikKamp/Packing/blob/27f71632d8655ae4b6a049410a401976748b94e3/polygon/l4/m5/n5/polygon_n5_m5_l4.txt)는 단위 변으로 약 3.54903475976의 수치 배치를 제공한다. 논문은 작은 사례 일부가 풀렸다고 적지만 이 문단과 좌표 파일에서 해당 행의 최적성 증명을 특정하지 못했다.
- [PolyPack 667](https://polypack.fly.dev/api/submissions/667)의 3.549034755213296은 가까운 수치다. [Quorum의 구성 과제](https://github.com/QuorumCo/quorum-regular-pentagon-packing-in-a-square-n5)와 [채점기](https://github.com/QuorumCo/quorum-regular-pentagon-packing-in-a-square-n5/blob/main/benchmark.py#L165-L211)는 단위 정사각형 안의 공통 외접반지름을 채점한다. 근접한 점수나 제출 가능성으로 전역 최적성을 판정할 수 없다.

## 재현

[증명과 가지 배제 예](proof.md) · [검산기](verify.py) · [수체](field5.py) · [중심 검사](centres.py)

Python 3.10 이상 표준 라이브러리로 실행한다. 빈 폴더에 이 자료를 풀고 아래 명령을 실행한다. 설치, 네트워크, 무작위 탐색, 별도 좌표 입력은 없다. 첫 줄의 해시 검사는 macOS 기준이다. Linux에서는 sha256sum -c SHA256SUMS를 쓸 수 있다.

    shasum -a 256 -c SHA256SUMS
    python3 -IBS verify.py
    python3 -IBS draw.py

마지막 명령은 선택 사항으로 그림을 다시 쓴다. 핵심 검사는 20개 벽 조건, 10개 쌍, P86의 정확한 달성, 108개 방향 조합, 예외 중심 배치 110개에서 출발한 150,858개 노드를 확인한다. 마지막 줄에 PASS가 있어야 한다. 단언을 끄면 프로그램이 중단된다.

그림은 [draw.py](draw.py)가 수식에서 독립적으로 그린 벡터 도형이다. 점은 조각 중심, 주황 표지는 두 점접촉과 두 변접촉이다. 제3자 그림·글꼴·로고를 포함하지 않는다. 출처에서 사용한 것은 수학적 수치와 사실이며 계산 코드와 설명은 이 자료용으로 작성했다. 그림의 부동소수 연산은 증명에 사용하지 않는다.
